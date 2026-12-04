module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Multiscale Parareal Iteration, Superlinear Contraction, IMEX Relaxation, and Block Partitions

This module develops five interlocking components of multiscale and parallel-in-time numerical
integration:
1. **Prefix-skipping optimized parareal (`optPararealStep`, `optPararealIter`)**: prefix-preserving
   parareal predictor–corrector sweeps that freeze already-converged slices $n < k$, exact
   equivalence with standard parareal (`optPararealIter_eq_pararealIter`), prefix exactness,
   unconditional finite-horizon convergence, and finite-horizon fixed-point characterization.
2. **Multiscale projection–lifting parareal (`multiscaleFineProp`, `multiscalePararealIter`,
   `optMultiscalePararealIter`)**: coarse-space parareal iteration driven by lifted-fine-projected
   slice propagators $u \mapsto P_n(F_n(L_n(u)))$, equivalence of standard and prefix-skipping
   multiscale iterations, finite-horizon convergence, and exact closure reduction when
   $P_n \circ F_n \circ L_n = F_{M,n}$.
3. **Superlinear binomial parareal contraction (`norm_pararealIter_sub_seqTraj_le`,
   `norm_optPararealIter_sub_seqTraj_le`)**: finite-horizon error bound
   $\|y^k_n - \mathcal{T}_F(y_0)(n)\| \le \binom{n}{k} \varepsilon^k \max(1, L_G)^{n-k} E_0$ on
   seminormed commutative additive groups and strict error decay for $\varepsilon < 1$.
4. **Algebraic IMEX relaxation convex combination (`imexRelaxUpdate`)**: convex-combination
   formulation of implicit–explicit relaxation steps, implicit linear-solve equivalence,
   uniform-in-$\varepsilon$ positivity and convex-hull interval containment,
   $O(\varepsilon / (\Delta t\,\tau))$ asymptotic-preserving deviation estimate, and
   $\varepsilon \to 0$ asymptotic-preserving convergence.
5. **Local stability-clamped time step and static block partitions (`clampedTimeStep`,
   `blockPartitionStart`, `blockPartitionEnd`, `blockPartitionSize`)**: stability-clamped step
   bounds, exact load-balanced block sizes, endpoint and block-adjacency identities, interval
   partition union and pairwise disjointness on $\{1, \dots, W\}$, and total work conservation.

## Main declarations

- `optPararealStep`, `optPararealIter`, `optPararealStep_of_le`, `optPararealStep_succ_of_le`,
  `optPararealIter_eq_pararealIter`, `optPararealIter_eq_seqTraj_of_le`,
  `optPararealIter_eq_seqTraj_of_horizon`, `isPararealFixedPointOn_optPararealIter`:
  prefix-skipping parareal operator, equivalence with `pararealIter`, and finite-step exact
  convergence.
- `multiscaleFineProp`, `multiscalePararealIter`, `optMultiscalePararealIter`,
  `optMultiscalePararealIter_eq_multiscalePararealIter`, `multiscalePararealIter_eq_seqTraj_of_le`,
  `multiscalePararealIter_eq_seqTraj_of_horizon`, `multiscalePararealIter_eq_of_closure`,
  `optMultiscalePararealIter_eq_of_closure`: projection–lifting multiscale parareal operators,
  equivalence, convergence, and exact closure reduction.
- `norm_pararealIter_sub_seqTraj_le`, `norm_optPararealIter_sub_seqTraj_le`,
  `norm_pararealIter_diag_lt_of_lt_one`: superlinear binomial parareal error estimate and strict
  diagonal contraction.
- `imexRelaxUpdate`, `imexRelaxUpdate_eq_implicit_solve`, `imexRelaxUpdate_nonneg`,
  `imexRelaxUpdate_mem_Icc`, `imexRelaxUpdate_sub_eqVal`, `abs_imexRelaxUpdate_sub_eqVal_le`,
  `tendsto_imexRelaxUpdate_zero`: IMEX relaxation convex combination and asymptotic-preserving
  properties.
- `clampedTimeStep`, `clampedTimeStep_pos`, `clampedTimeStep_le_stab`, `clampedTimeStep_le_max`,
  `blockPartitionStart`, `blockPartitionEnd`, `blockPartitionSize`, `blockPartitionSize_eq`,
  `blockPartitionStart_le_succ_blockPartitionEnd`, `blockPartitionStart_succ`,
  `blockPartitionStart_zero`, `blockPartitionEnd_last`, `biUnion_Icc_blockPartition`,
  `pairwiseDisjoint_Icc_blockPartition`, `sum_blockPartitionSize`: clamped time step and static
  block partition identities.
-/

@[expose] public section

namespace NumericalAnalysis

section PrefixSkippingParareal

variable {X : Type*} [AddCommGroup X]

/-- Prefix-skipping parareal sweep at outer iteration $k$: slices $n < k$ preserve $y(n + 1)$
unchanged, while slices $n \ge k$ propagate via the defect-corrected coarse recurrence
$G_n(z(n)) + F_n(y(n)) - G_n(y(n))$. -/
def optPararealStep (G F : ℕ → X → X) (k : ℕ) (y : ℕ → X) : ℕ → X
  | 0 => y 0
  | n + 1 =>
    if n < k then y (n + 1)
    else G n (optPararealStep G F k y n) + F n (y n) - G n (y n)

/-- Equational unfolding of `optPararealStep` at slice index $n \in \mathbb{N}$. -/
lemma optPararealStep_def (G F : ℕ → X → X) (k : ℕ) (y : ℕ → X) (n : ℕ) :
    optPararealStep G F k y n =
      match n with
      | 0 => y 0
      | m + 1 =>
        if m < k then y (m + 1)
        else G m (optPararealStep G F k y m) + F m (y m) - G m (y m) := by
  cases n <;> rfl

/-- Initial-node evaluation of `optPararealStep`. -/
@[simp, grind =]
lemma optPararealStep_zero (G F : ℕ → X → X) (k : ℕ) (y : ℕ → X) :
    optPararealStep G F k y 0 = y 0 := rfl

/-- Successor-node recurrence of `optPararealStep`. -/
@[simp, grind =]
lemma optPararealStep_succ (G F : ℕ → X → X) (k : ℕ) (y : ℕ → X) (n : ℕ) :
    optPararealStep G F k y (n + 1) =
      if n < k then y (n + 1)
      else G n (optPararealStep G F k y n) + F n (y n) - G n (y n) := rfl

/-- Prefix invariance of `optPararealStep`: for every node $n \le k$, `optPararealStep` leaves
$y(n)$ unchanged. -/
lemma optPararealStep_of_le (G F : ℕ → X → X) (k : ℕ) (y : ℕ → X) {n : ℕ} (hn : n ≤ k) :
    optPararealStep G F k y n = y n := by
  cases n with
  | zero => rfl
  | succ m => exact ite_eq_left (Nat.lt_of_succ_le hn)

/-- Active-tail recurrence of `optPararealStep`: for $k \le n$, `optPararealStep` updates
$n + 1$ via the defect-corrected coarse step. -/
lemma optPararealStep_succ_of_le (G F : ℕ → X → X) {k n : ℕ} (y : ℕ → X) (hk : k ≤ n) :
    optPararealStep G F k y (n + 1) =
      G n (optPararealStep G F k y n) + F n (y n) - G n (y n) :=
  ite_eq_right (Nat.not_lt.mpr hk)

/-- Prefix-skipping parareal iterate family initialized at the coarse sequential rollout
$\mathcal{T}_G(y_0)$ and advancing via `optPararealStep G F k` at sweep $k$. -/
def optPararealIter (G F : ℕ → X → X) (y₀ : X) : ℕ → ℕ → X
  | 0 => seqTraj G y₀
  | k + 1 => optPararealStep G F k (optPararealIter G F y₀ k)

/-- Equational unfolding of `optPararealIter` at outer iteration $k \in \mathbb{N}$. -/
lemma optPararealIter_def (G F : ℕ → X → X) (y₀ : X) (k : ℕ) :
    optPararealIter G F y₀ k =
      match k with
      | 0 => seqTraj G y₀
      | m + 1 => optPararealStep G F m (optPararealIter G F y₀ m) := by
  cases k <;> rfl

/-- Zeroth iterate of `optPararealIter` equals the coarse rollout $\mathcal{T}_G(y_0)$. -/
@[simp, grind =]
lemma optPararealIter_zero (G F : ℕ → X → X) (y₀ : X) :
    optPararealIter G F y₀ 0 = seqTraj G y₀ := rfl

/-- Successor iterate of `optPararealIter` applies `optPararealStep` at index $k$. -/
@[simp, grind =]
lemma optPararealIter_succ (G F : ℕ → X → X) (y₀ : X) (k : ℕ) :
    optPararealIter G F y₀ (k + 1) = optPararealStep G F k (optPararealIter G F y₀ k) := rfl

/-- Exact equivalence between prefix-skipping parareal `optPararealIter` and standard parareal
`pararealIter` initialized at $\mathcal{T}_G(y_0)$ for all outer sweeps $k$ and nodes $n$. -/
theorem optPararealIter_eq_pararealIter (G F : ℕ → X → X) (y₀ : X) (k n : ℕ) :
    optPararealIter G F y₀ k n = pararealIter G F y₀ (seqTraj G y₀) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ihk =>
    induction n with
    | zero =>
      rw [optPararealIter_succ, optPararealStep_zero, ihk 0, pararealIter_succ,
        pararealStep_zero]
      exact pararealIter_seqTraj_eq_seqTraj_of_le G F y₀ (Nat.zero_le k)
    | succ n ihn =>
      rw [optPararealIter_succ, optPararealStep_succ]
      split_ifs with hnk
      · rw [ihk (n + 1),
          pararealIter_seqTraj_eq_seqTraj_of_le G F y₀ (Nat.succ_le_of_lt hnk),
          pararealIter_seqTraj_eq_seqTraj_of_le G F y₀
            (Nat.le_succ_of_le (Nat.succ_le_of_lt hnk))]
      · rw [← optPararealIter_succ, ihn, ihk n, pararealIter_succ, pararealStep_succ,
          add_sub_assoc]

/-- Prefix exactness of `optPararealIter`: at outer sweep $k$, every node $n \le k$ agrees with
the exact fine sequential trajectory $\mathcal{T}_F(y_0)(n)$. -/
theorem optPararealIter_eq_seqTraj_of_le (G F : ℕ → X → X) (y₀ : X) {k n : ℕ} (hn : n ≤ k) :
    optPararealIter G F y₀ k n = seqTraj F y₀ n := by
  rw [optPararealIter_eq_pararealIter, pararealIter_seqTraj_eq_seqTraj_of_le G F y₀ hn]

/-- Finite-horizon convergence of `optPararealIter`: for $k \ge N$ and $n \le N$, the iterate
agrees with $\mathcal{T}_F(y_0)(n)$. -/
theorem optPararealIter_eq_seqTraj_of_horizon (G F : ℕ → X → X) (y₀ : X)
    {N k : ℕ} (hNk : N ≤ k) {n : ℕ} (hn : n ≤ N) :
    optPararealIter G F y₀ k n = seqTraj F y₀ n :=
  optPararealIter_eq_seqTraj_of_le G F y₀ (hn.trans hNk)

/-- At sweep $k = N$, `optPararealIter` yields an exact parareal fixed point on
$\{0, \dots, N\}$. -/
theorem isPararealFixedPointOn_optPararealIter (G F : ℕ → X → X) (y₀ : X) (N : ℕ) :
    IsPararealFixedPointOn G F y₀ N (optPararealIter G F y₀ N) :=
  (isPararealFixedPointOn_iff_eq_seqTraj G F y₀ N _).mpr
    (fun _ hn ↦ optPararealIter_eq_seqTraj_of_le G F y₀ hn)

end PrefixSkippingParareal

section MultiscaleParareal

/-- Coarse-space effective fine propagator $u \mapsto P_n(F_n(L_n(u)))$ induced by lifting
operators $L_n : M \to K$, fine-scale propagators $F_n : K \to K$, and projection operators
$P_n : K \to M$. -/
def multiscaleFineProp {K M : Type*} (P : ℕ → K → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (n : ℕ) (u : M) : M :=
  P n (F n (L n u))

/-- Function-level unfolding of `multiscaleFineProp`. -/
lemma multiscaleFineProp_def {K M : Type*} (P : ℕ → K → M) (F : ℕ → K → K) (L : ℕ → M → K) :
    multiscaleFineProp P F L = fun n u ↦ P n (F n (L n u)) := rfl

/-- Pointwise evaluation of `multiscaleFineProp`. -/
@[simp, grind =]
lemma multiscaleFineProp_apply {K M : Type*} (P : ℕ → K → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (n : ℕ) (u : M) :
    multiscaleFineProp P F L n u = P n (F n (L n u)) := rfl

variable {K M : Type*} [AddCommGroup M]

/-- Multiscale projection–lifting parareal iterate family on the coarse state group $M$,
initialized at $\mathcal{T}_G(u_0)$ with effective fine propagator `multiscaleFineProp P F L`. -/
def multiscalePararealIter (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K) (P : ℕ → K → M)
    (u₀ : M) : ℕ → ℕ → M :=
  pararealIter G (multiscaleFineProp P F L) u₀ (seqTraj G u₀)

/-- Function-level unfolding of `multiscalePararealIter`. -/
lemma multiscalePararealIter_def (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) :
    multiscalePararealIter G F L P u₀ =
      pararealIter G (multiscaleFineProp P F L) u₀ (seqTraj G u₀) := rfl

/-- Pointwise evaluation of `multiscalePararealIter`. -/
@[grind =]
lemma multiscalePararealIter_apply (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) (k n : ℕ) :
    multiscalePararealIter G F L P u₀ k n =
      pararealIter G (multiscaleFineProp P F L) u₀ (seqTraj G u₀) k n := rfl

/-- Zeroth iterate of `multiscalePararealIter` equals the coarse rollout $\mathcal{T}_G(u_0)$. -/
@[simp, grind =]
lemma multiscalePararealIter_zero (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) :
    multiscalePararealIter G F L P u₀ 0 = seqTraj G u₀ := rfl

/-- Successor iterate of `multiscalePararealIter` applies `pararealStep` with
`multiscaleFineProp P F L`. -/
@[simp, grind =]
lemma multiscalePararealIter_succ (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) (k : ℕ) :
    multiscalePararealIter G F L P u₀ (k + 1) =
      pararealStep G (multiscaleFineProp P F L) u₀ (multiscalePararealIter G F L P u₀ k) := rfl

/-- Prefix-skipping optimized multiscale projection–lifting parareal iterate family on $M$. -/
def optMultiscalePararealIter (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) : ℕ → ℕ → M :=
  optPararealIter G (multiscaleFineProp P F L) u₀

/-- Function-level unfolding of `optMultiscalePararealIter`. -/
lemma optMultiscalePararealIter_def (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) :
    optMultiscalePararealIter G F L P u₀ = optPararealIter G (multiscaleFineProp P F L) u₀ := rfl

/-- Pointwise evaluation of `optMultiscalePararealIter`. -/
@[grind =]
lemma optMultiscalePararealIter_apply (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) (k n : ℕ) :
    optMultiscalePararealIter G F L P u₀ k n =
      optPararealIter G (multiscaleFineProp P F L) u₀ k n := rfl

/-- Zeroth iterate of `optMultiscalePararealIter` equals $\mathcal{T}_G(u_0)$. -/
@[simp, grind =]
lemma optMultiscalePararealIter_zero (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) :
    optMultiscalePararealIter G F L P u₀ 0 = seqTraj G u₀ := rfl

/-- Successor iterate of `optMultiscalePararealIter` applies `optPararealStep` with
`multiscaleFineProp P F L`. -/
@[simp, grind =]
lemma optMultiscalePararealIter_succ (G : ℕ → M → M) (F : ℕ → K → K) (L : ℕ → M → K)
    (P : ℕ → K → M) (u₀ : M) (k : ℕ) :
    optMultiscalePararealIter G F L P u₀ (k + 1) =
      optPararealStep G (multiscaleFineProp P F L) k
        (optMultiscalePararealIter G F L P u₀ k) := rfl

/-- Equivalence between `optMultiscalePararealIter` and `multiscalePararealIter` for all outer
sweeps $k$ and nodes $n$. -/
theorem optMultiscalePararealIter_eq_multiscalePararealIter (G : ℕ → M → M) (F : ℕ → K → K)
    (L : ℕ → M → K) (P : ℕ → K → M) (u₀ : M) (k n : ℕ) :
    optMultiscalePararealIter G F L P u₀ k n = multiscalePararealIter G F L P u₀ k n :=
  optPararealIter_eq_pararealIter G (multiscaleFineProp P F L) u₀ k n

/-- Prefix exactness of `multiscalePararealIter`: for $n \le k$, iterate $k$ agrees with the
sequential rollout of the projected fine propagator `multiscaleFineProp P F L`. -/
theorem multiscalePararealIter_eq_seqTraj_of_le (G : ℕ → M → M) (F : ℕ → K → K)
    (L : ℕ → M → K) (P : ℕ → K → M) (u₀ : M) {k n : ℕ} (hn : n ≤ k) :
    multiscalePararealIter G F L P u₀ k n = seqTraj (multiscaleFineProp P F L) u₀ n :=
  pararealIter_seqTraj_eq_seqTraj_of_le G (multiscaleFineProp P F L) u₀ hn

/-- Finite-horizon convergence of `multiscalePararealIter` for $N \le k$ and $n \le N$. -/
theorem multiscalePararealIter_eq_seqTraj_of_horizon (G : ℕ → M → M) (F : ℕ → K → K)
    (L : ℕ → M → K) (P : ℕ → K → M) (u₀ : M) {N k : ℕ} (hNk : N ≤ k) {n : ℕ} (hn : n ≤ N) :
    multiscalePararealIter G F L P u₀ k n = seqTraj (multiscaleFineProp P F L) u₀ n :=
  multiscalePararealIter_eq_seqTraj_of_le G F L P u₀ (hn.trans hNk)

/-- Exact closure reduction: when $P_n(F_n(L_n(u))) = F_{M,n}(u)$ for all $n$ and $u$,
`multiscalePararealIter` reduces identically to single-level `pararealIter` for $(G, F_M)$. -/
theorem multiscalePararealIter_eq_of_closure (G F_M : ℕ → M → M) (F : ℕ → K → K)
    (L : ℕ → M → K) (P : ℕ → K → M)
    (hClosure : ∀ n u, P n (F n (L n u)) = F_M n u) (u₀ : M) :
    multiscalePararealIter G F L P u₀ = pararealIter G F_M u₀ (seqTraj G u₀) := by
  have hProp : multiscaleFineProp P F L = F_M := funext fun n ↦ funext (hClosure n)
  rw [multiscalePararealIter_def, hProp]

/-- Exact closure reduction for `optMultiscalePararealIter`. -/
theorem optMultiscalePararealIter_eq_of_closure (G F_M : ℕ → M → M) (F : ℕ → K → K)
    (L : ℕ → M → K) (P : ℕ → K → M)
    (hClosure : ∀ n u, P n (F n (L n u)) = F_M n u) (u₀ : M) :
    optMultiscalePararealIter G F L P u₀ = optPararealIter G F_M u₀ := by
  have hProp : multiscaleFineProp P F L = F_M := funext fun n ↦ funext (hClosure n)
  rw [optMultiscalePararealIter_def, hProp]

end MultiscaleParareal

section SuperlinearPararealContraction

/-- Superlinear binomial parareal error estimate on a seminormed commutative additive group: if the
propagator defect $F_n - G_n$ is $\varepsilon$-Lipschitz and $G_n$ is $L_G$-Lipschitz on
$n < N$, and the initial guess satisfies $\|y^0_n - \mathcal{T}_F(y_0)(n)\| \le E_0$ for all
$n \le N$, then for every $k \in \mathbb{N}$ and $n \le N$,
$\|y^k_n - \mathcal{T}_F(y_0)(n)\| \le \binom{n}{k} \varepsilon^k \max(1, L_G)^{n - k} E_0$. -/
theorem norm_pararealIter_sub_seqTraj_le {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (N : ℕ) (ε LG E₀ : ℝ)
    (hε : 0 ≤ ε) (hLG : 0 ≤ LG) (hE₀ : 0 ≤ E₀)
    (hDiff : ∀ n < N, ∀ x y, ‖(F n x - G n x) - (F n y - G n y)‖ ≤ ε * ‖x - y‖)
    (hCoarse : ∀ n < N, ∀ x y, ‖G n x - G n y‖ ≤ LG * ‖x - y‖)
    (hInit : ∀ n ≤ N, ‖pararealIter G F y₀ yInit 0 n - seqTraj F y₀ n‖ ≤ E₀)
    (k n : ℕ) (hn : n ≤ N) :
    ‖pararealIter G F y₀ yInit k n - seqTraj F y₀ n‖ ≤
      (Nat.choose n k : ℝ) * ε ^ k * (max 1 LG) ^ (n - k) * E₀ := by
  have hM_ge_one : 1 ≤ max 1 LG := le_max_left 1 LG
  have hM_nonneg : 0 ≤ max 1 LG := le_max_of_le_right hLG
  induction k generalizing n with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, Nat.sub_zero]
    exact (hInit n hn).trans (le_mul_of_one_le_left hE₀ (one_le_pow₀ hM_ge_one))
  | succ k ihk =>
    induction n with
    | zero =>
      rw [pararealIter_succ, pararealStep_zero, seqTraj_zero, sub_self, norm_zero]
      positivity
    | succ n ihn =>
      have hn_lt : n < N := Nat.lt_of_succ_le hn
      have hn_le : n ≤ N := hn_lt.le
      have hdecomp :
          pararealIter G F y₀ yInit (k + 1) (n + 1) - seqTraj F y₀ (n + 1) =
            (G n (pararealIter G F y₀ yInit (k + 1) n) - G n (seqTraj F y₀ n)) +
              ((F n (pararealIter G F y₀ yInit k n) - G n (pararealIter G F y₀ yInit k n)) -
                (F n (seqTraj F y₀ n) - G n (seqTraj F y₀ n))) := by
        rw [pararealIter_succ, pararealStep_succ, seqTraj_succ]
        abel
      have htri :
          ‖pararealIter G F y₀ yInit (k + 1) (n + 1) - seqTraj F y₀ (n + 1)‖ ≤
            ‖G n (pararealIter G F y₀ yInit (k + 1) n) - G n (seqTraj F y₀ n)‖ +
              ‖(F n (pararealIter G F y₀ yInit k n) - G n (pararealIter G F y₀ yInit k n)) -
                (F n (seqTraj F y₀ n) - G n (seqTraj F y₀ n))‖ := by
        rw [hdecomp]
        exact norm_add_le _ _
      have h1 :
          ‖G n (pararealIter G F y₀ yInit (k + 1) n) - G n (seqTraj F y₀ n)‖ ≤
            (max 1 LG) * ‖pararealIter G F y₀ yInit (k + 1) n - seqTraj F y₀ n‖ := by
        refine (hCoarse n hn_lt _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right 1 LG) (norm_nonneg _)
      have h2 :
          ‖(F n (pararealIter G F y₀ yInit k n) - G n (pararealIter G F y₀ yInit k n)) -
              (F n (seqTraj F y₀ n) - G n (seqTraj F y₀ n))‖ ≤
            ε * ‖pararealIter G F y₀ yInit k n - seqTraj F y₀ n‖ :=
        hDiff n hn_lt _ _
      have hRec1 :
          (max 1 LG) * ‖pararealIter G F y₀ yInit (k + 1) n - seqTraj F y₀ n‖ ≤
            (Nat.choose n (k + 1) : ℝ) * ε ^ (k + 1) *
              (max 1 LG) ^ ((n + 1) - (k + 1)) * E₀ := by
        rcases le_or_gt n k with hnk | hkn
        · rw [pararealIter_succ_eq_seqTraj_of_le G F y₀ yInit hnk, sub_self, norm_zero, mul_zero]
          positivity
        · have hstep := mul_le_mul_of_nonneg_left (ihn hn_le) hM_nonneg
          refine hstep.trans_eq ?_
          have hexp : (n + 1) - (k + 1) = (n - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ']
          ring
      have hRec2 :
          ε * ‖pararealIter G F y₀ yInit k n - seqTraj F y₀ n‖ ≤
            (Nat.choose n k : ℝ) * ε ^ (k + 1) *
              (max 1 LG) ^ ((n + 1) - (k + 1)) * E₀ := by
        have hstep := mul_le_mul_of_nonneg_left (ihk n hn_le) hε
        refine hstep.trans_eq ?_
        have hexp : (n + 1) - (k + 1) = n - k := Nat.succ_sub_succ n k
        rw [hexp, pow_succ']
        ring
      calc
        ‖pararealIter G F y₀ yInit (k + 1) (n + 1) - seqTraj F y₀ (n + 1)‖
            ≤ ‖G n (pararealIter G F y₀ yInit (k + 1) n) - G n (seqTraj F y₀ n)‖ +
                ‖(F n (pararealIter G F y₀ yInit k n) - G n (pararealIter G F y₀ yInit k n)) -
                  (F n (seqTraj F y₀ n) - G n (seqTraj F y₀ n))‖ := htri
        _ ≤ (max 1 LG) * ‖pararealIter G F y₀ yInit (k + 1) n - seqTraj F y₀ n‖ +
              ε * ‖pararealIter G F y₀ yInit k n - seqTraj F y₀ n‖ := add_le_add h1 h2
        _ ≤ (Nat.choose n (k + 1) : ℝ) * ε ^ (k + 1) * (max 1 LG) ^ ((n + 1) - (k + 1)) * E₀ +
              (Nat.choose n k : ℝ) * ε ^ (k + 1) * (max 1 LG) ^ ((n + 1) - (k + 1)) * E₀ :=
            add_le_add hRec1 hRec2
        _ = (Nat.choose (n + 1) (k + 1) : ℝ) * ε ^ (k + 1) *
              (max 1 LG) ^ ((n + 1) - (k + 1)) * E₀ := by
            rw [Nat.choose_succ_succ, Nat.cast_add]
            ring

/-- Superlinear binomial parareal error estimate for prefix-skipping `optPararealIter`. -/
theorem norm_optPararealIter_sub_seqTraj_le {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (y₀ : X) (N : ℕ) (ε LG E₀ : ℝ)
    (hε : 0 ≤ ε) (hLG : 0 ≤ LG) (hE₀ : 0 ≤ E₀)
    (hDiff : ∀ n < N, ∀ x y, ‖(F n x - G n x) - (F n y - G n y)‖ ≤ ε * ‖x - y‖)
    (hCoarse : ∀ n < N, ∀ x y, ‖G n x - G n y‖ ≤ LG * ‖x - y‖)
    (hInit : ∀ n ≤ N, ‖seqTraj G y₀ n - seqTraj F y₀ n‖ ≤ E₀)
    (k n : ℕ) (hn : n ≤ N) :
    ‖optPararealIter G F y₀ k n - seqTraj F y₀ n‖ ≤
      (Nat.choose n k : ℝ) * ε ^ k * (max 1 LG) ^ (n - k) * E₀ := by
  rw [optPararealIter_eq_pararealIter]
  exact norm_pararealIter_sub_seqTraj_le G F y₀ (seqTraj G y₀) N ε LG E₀
    hε hLG hE₀ hDiff hCoarse hInit k n hn

/-- Diagonal strict error contraction for $\varepsilon < 1$ and $0 < E_0$: at node $n \ge 1$ and
sweep $k = n$, the binomial contraction bound yields $\|y^n_n - \mathcal{T}_F(y_0)(n)\| < E_0$. -/
theorem norm_pararealIter_diag_lt_of_lt_one {X : Type*} [SeminormedAddCommGroup X]
    (G F : ℕ → X → X) (y₀ : X) (yInit : ℕ → X) (N : ℕ) (ε LG E₀ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hLG : 0 ≤ LG) (hE₀ : 0 < E₀)
    (hDiff : ∀ n < N, ∀ x y, ‖(F n x - G n x) - (F n y - G n y)‖ ≤ ε * ‖x - y‖)
    (hCoarse : ∀ n < N, ∀ x y, ‖G n x - G n y‖ ≤ LG * ‖x - y‖)
    (hInit : ∀ n ≤ N, ‖pararealIter G F y₀ yInit 0 n - seqTraj F y₀ n‖ ≤ E₀)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ‖pararealIter G F y₀ yInit n n - seqTraj F y₀ n‖ < E₀ := by
  have hbd := norm_pararealIter_sub_seqTraj_le G F y₀ yInit N ε LG E₀
    hε0 hLG hE₀.le hDiff hCoarse hInit n n hnN
  rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hbd
  exact hbd.trans_lt (mul_lt_of_lt_one_left hE₀ (pow_lt_one₀ hε0 hε1 (by omega)))

/-- Concrete scalar linear-contraction witness on $\mathbb{R}$ with $G_n(x) = \frac{1}{2} x$,
$F_n(x) = \frac{1}{4} x$, and $y_0 = 1$: verifies the contraction hypotheses with
$\varepsilon = \frac{1}{4} < 1$, $L_G = \frac{1}{2}$, and $E_0 = \frac{1}{4}$ on $N = 2$,
strict error decay $\|y^1_2 - y^*_2\| < \|y^0_2 - y^*_2\|$, and exact two-sweep convergence. -/
theorem scalarLinearParareal_contraction_witness :
    let G : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x
    let F : ℕ → ℝ → ℝ := fun _ x ↦ (1 / 4 : ℝ) * x
    (∀ n : ℕ, ∀ x y : ℝ,
      ‖(F n x - G n x) - (F n y - G n y)‖ ≤ (1 / 4 : ℝ) * ‖x - y‖) ∧
    (∀ n : ℕ, ∀ x y : ℝ, ‖G n x - G n y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) ∧
    (∀ n ≤ 2, ‖seqTraj G (1 : ℝ) n - seqTraj F (1 : ℝ) n‖ ≤ (1 / 4 : ℝ)) ∧
    ‖optPararealIter G F (1 : ℝ) 1 2 - seqTraj F (1 : ℝ) 2‖ ≤
      (Nat.choose 2 1 : ℝ) * (1 / 4 : ℝ) ^ 1 * (max 1 (1 / 2 : ℝ)) ^ (2 - 1) * (1 / 4 : ℝ) ∧
    ‖optPararealIter G F (1 : ℝ) 1 2 - seqTraj F (1 : ℝ) 2‖ <
      ‖optPararealIter G F (1 : ℝ) 0 2 - seqTraj F (1 : ℝ) 2‖ ∧
    optPararealIter G F (1 : ℝ) 2 2 = seqTraj F (1 : ℝ) 2 := by
  intro G F
  have hDiff : ∀ n : ℕ, ∀ x y : ℝ,
      ‖(F n x - G n x) - (F n y - G n y)‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
    intro n x y
    have hrew : (F n x - G n x) - (F n y - G n y) = (-1 / 4 : ℝ) * (x - y) := by
      simp only [F, G]
      ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    norm_num
  have hCoarse : ∀ n : ℕ, ∀ x y : ℝ, ‖G n x - G n y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro n x y
    have hrew : G n x - G n y = (1 / 2 : ℝ) * (x - y) := by
      simp only [G]
      ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    norm_num
  have hInit : ∀ n ≤ 2, ‖seqTraj G (1 : ℝ) n - seqTraj F (1 : ℝ) n‖ ≤ (1 / 4 : ℝ) := by
    intro n hn
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
      · simp only [seqTraj_succ, seqTraj_zero, mul_one, F, G, Real.norm_eq_abs]
        norm_num
  refine ⟨hDiff, hCoarse, hInit, ?_, ?_, ?_⟩
  · exact norm_optPararealIter_sub_seqTraj_le G F 1 2 (1 / 4) (1 / 2) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (fun n _ ↦ hDiff n) (fun n _ ↦ hCoarse n)
      hInit 1 2 (by norm_num)
  · simp only [optPararealIter_succ, optPararealIter_zero, optPararealStep_succ,
      optPararealStep_zero, seqTraj_succ, seqTraj_zero, mul_one, F, G, Real.norm_eq_abs]
    split_ifs <;> first | omega | norm_num
  · exact optPararealIter_eq_seqTraj_of_le G F 1 le_rfl

end SuperlinearPararealContraction

section IMEXRelaxationAP

/-- Algebraic IMEX relaxation convex-combination update combining a post-advection state $f^*$
and a local equilibrium state $f_{\mathrm{eq}}$ with Knudsen number $\varepsilon$, time step
$\Delta t$, and relaxation rate $\tau$:
$\frac{\varepsilon}{\varepsilon + \Delta t\,\tau} f^* +
\frac{\Delta t\,\tau}{\varepsilon + \Delta t\,\tau} f_{\mathrm{eq}}$. -/
noncomputable def imexRelaxUpdate (ε dt τ fStar eqVal : ℝ) : ℝ :=
  (ε / (ε + dt * τ)) * fStar + ((dt * τ) / (ε + dt * τ)) * eqVal

/-- Function-level unfolding of `imexRelaxUpdate`. -/
lemma imexRelaxUpdate_def :
    imexRelaxUpdate = fun ε dt τ fStar eqVal ↦
      (ε / (ε + dt * τ)) * fStar + ((dt * τ) / (ε + dt * τ)) * eqVal := rfl

/-- Pointwise evaluation of `imexRelaxUpdate`. -/
@[simp, grind =]
lemma imexRelaxUpdate_apply (ε dt τ fStar eqVal : ℝ) :
    imexRelaxUpdate ε dt τ fStar eqVal =
      (ε / (ε + dt * τ)) * fStar + ((dt * τ) / (ε + dt * τ)) * eqVal := rfl

/-- Implicit linear-solve representation of `imexRelaxUpdate`: for $\varepsilon > 0$,
$\Delta t \ge 0$, and $\tau \ge 0$, the convex combination equals the implicit relaxation solve
$\frac{f^* + (\Delta t\,\tau / \varepsilon) f_{\mathrm{eq}}}{1 + \Delta t\,\tau / \varepsilon}$. -/
theorem imexRelaxUpdate_eq_implicit_solve {ε dt τ : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (fStar eqVal : ℝ) :
    imexRelaxUpdate ε dt τ fStar eqVal =
      (fStar + (dt * τ / ε) * eqVal) / (1 + dt * τ / ε) := by
  have hden : ε + dt * τ ≠ 0 := (add_pos_of_pos_of_nonneg hε (mul_nonneg hdt hτ)).ne'
  have h1 : 1 + dt * τ / ε ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hdt hτ) hε.le)).ne'
  rw [imexRelaxUpdate_apply]
  field_simp [hε.ne', hden, h1]

/-- Fixed-point equivalence for the implicit relaxation equation
$f = f^* + \frac{\Delta t\,\tau}{\varepsilon}(f_{\mathrm{eq}} - f)$ when $\varepsilon > 0$,
$\Delta t \ge 0$, and $\tau \ge 0$. -/
theorem eq_imexRelaxUpdate_iff {ε dt τ : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (f fStar eqVal : ℝ) :
    f = fStar + (dt * τ / ε) * (eqVal - f) ↔ f = imexRelaxUpdate ε dt τ fStar eqVal := by
  rw [imexRelaxUpdate_eq_implicit_solve hε hdt hτ fStar eqVal]
  have h1 : 1 + dt * τ / ε ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hdt hτ) hε.le)).ne'
  constructor
  · intro hf
    rw [eq_div_iff h1]
    linarith
  · intro hf
    rw [hf]
    field_simp [h1]
    ring

/-- Uniform-in-$\varepsilon$ nonnegativity preservation: whenever $\varepsilon > 0$,
$\Delta t \ge 0$, $\tau \ge 0$, $f^* \ge 0$, and $f_{\mathrm{eq}} \ge 0$, the IMEX relaxation
update satisfies `0 ≤ imexRelaxUpdate ε dt τ fStar eqVal`. -/
theorem imexRelaxUpdate_nonneg {ε dt τ fStar eqVal : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (hf : 0 ≤ fStar) (heq : 0 ≤ eqVal) :
    0 ≤ imexRelaxUpdate ε dt τ fStar eqVal := by
  rw [imexRelaxUpdate_apply]
  have hden : 0 ≤ ε + dt * τ := (add_pos_of_pos_of_nonneg hε (mul_nonneg hdt hτ)).le
  exact add_nonneg
    (mul_nonneg (div_nonneg hε.le hden) hf)
    (mul_nonneg (div_nonneg (mul_nonneg hdt hτ) hden) heq)

/-- Convex-hull interval containment: for $\varepsilon > 0$, $\Delta t \ge 0$, and $\tau \ge 0$,
`imexRelaxUpdate ε dt τ fStar eqVal` lies in
$[\min(f^*, f_{\mathrm{eq}}), \max(f^*, f_{\mathrm{eq}})]$. -/
theorem imexRelaxUpdate_mem_Icc {ε dt τ : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (fStar eqVal : ℝ) :
    imexRelaxUpdate ε dt τ fStar eqVal ∈ Set.Icc (min fStar eqVal) (max fStar eqVal) := by
  have hden_pos : 0 < ε + dt * τ := add_pos_of_pos_of_nonneg hε (mul_nonneg hdt hτ)
  have hw1 : 0 ≤ ε / (ε + dt * τ) := div_nonneg hε.le hden_pos.le
  have hw2 : 0 ≤ (dt * τ) / (ε + dt * τ) := div_nonneg (mul_nonneg hdt hτ) hden_pos.le
  have hsum : ε / (ε + dt * τ) + (dt * τ) / (ε + dt * τ) = 1 := by
    rw [← add_div, div_self hden_pos.ne']
  rw [imexRelaxUpdate_apply, Set.mem_Icc]
  constructor
  · calc
      min fStar eqVal
          = (ε / (ε + dt * τ)) * min fStar eqVal +
              ((dt * τ) / (ε + dt * τ)) * min fStar eqVal := by
            rw [← add_mul, hsum, one_mul]
      _ ≤ (ε / (ε + dt * τ)) * fStar + ((dt * τ) / (ε + dt * τ)) * eqVal :=
          add_le_add
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hw1)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hw2)
  · calc
      (ε / (ε + dt * τ)) * fStar + ((dt * τ) / (ε + dt * τ)) * eqVal
          ≤ (ε / (ε + dt * τ)) * max fStar eqVal +
              ((dt * τ) / (ε + dt * τ)) * max fStar eqVal :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hw1)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hw2)
      _ = max fStar eqVal := by
          rw [← add_mul, hsum, one_mul]

/-- Ordered convex-hull interval containment: when $f^* \le f_{\mathrm{eq}}$,
`imexRelaxUpdate ε dt τ fStar eqVal ∈ Set.Icc fStar eqVal`. -/
theorem imexRelaxUpdate_mem_Icc_of_le {ε dt τ fStar eqVal : ℝ}
    (hε : 0 < ε) (hdt : 0 ≤ dt) (hτ : 0 ≤ τ) (h : fStar ≤ eqVal) :
    imexRelaxUpdate ε dt τ fStar eqVal ∈ Set.Icc fStar eqVal := by
  simpa only [min_eq_left h, max_eq_right h] using imexRelaxUpdate_mem_Icc hε hdt hτ fStar eqVal

/-- Exact algebraic deviation identity from local equilibrium: whenever
$\varepsilon + \Delta t\,\tau \neq 0$,
`imexRelaxUpdate ε dt τ fStar eqVal - eqVal = (ε / (ε + dt * τ)) * (fStar - eqVal)`. -/
theorem imexRelaxUpdate_sub_eqVal {ε dt τ : ℝ} (hden : ε + dt * τ ≠ 0) (fStar eqVal : ℝ) :
    imexRelaxUpdate ε dt τ fStar eqVal - eqVal =
      (ε / (ε + dt * τ)) * (fStar - eqVal) := by
  rw [imexRelaxUpdate_apply]
  field_simp [hden]
  ring

/-- Quantitative $O(\varepsilon / (\Delta t\,\tau))$ asymptotic-preserving deviation bound: for
$\varepsilon \ge 0$, $\Delta t > 0$, and $\tau > 0$,
$|f^{n+1} - f_{\mathrm{eq}}| \le \frac{\varepsilon}{\Delta t\,\tau} |f^* - f_{\mathrm{eq}}|$. -/
theorem abs_imexRelaxUpdate_sub_eqVal_le {ε dt τ : ℝ}
    (hε : 0 ≤ ε) (hdt : 0 < dt) (hτ : 0 < τ) (fStar eqVal : ℝ) :
    |imexRelaxUpdate ε dt τ fStar eqVal - eqVal| ≤ (ε / (dt * τ)) * |fStar - eqVal| := by
  have hdtτ : 0 < dt * τ := mul_pos hdt hτ
  have hden : 0 < ε + dt * τ := add_pos_of_nonneg_of_pos hε hdtτ
  rw [imexRelaxUpdate_sub_eqVal hden.ne', abs_mul, abs_of_nonneg (div_nonneg hε hden.le)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hε hdtτ (le_add_of_nonneg_left hε))
    (abs_nonneg _)

/-- Asymptotic-preserving limit as $\varepsilon \to 0$: for $\Delta t > 0$ and $\tau > 0$,
`imexRelaxUpdate ε dt τ fStar eqVal` converges to `eqVal` as $\varepsilon \to 0$. -/
theorem tendsto_imexRelaxUpdate_zero {dt τ : ℝ} (hdt : 0 < dt) (hτ : 0 < τ)
    (fStar eqVal : ℝ) :
    Filter.Tendsto (fun ε ↦ imexRelaxUpdate ε dt τ fStar eqVal) (nhds 0) (nhds eqVal) := by
  have hdtτ : 0 < dt * τ := mul_pos hdt hτ
  rw [Metric.tendsto_nhds]
  intro δ hδ
  refine Metric.eventually_nhds_iff.mpr
    ⟨min ((dt * τ) / 2) ((δ * (dt * τ)) / (2 * (|fStar - eqVal| + 1))), by positivity, ?_⟩
  intro ε hε
  rw [Real.dist_eq, sub_zero] at hε
  rw [Real.dist_eq]
  have hε1 : |ε| < (dt * τ) / 2 := hε.trans_le (min_le_left _ _)
  have hε2 : |ε| < (δ * (dt * τ)) / (2 * (|fStar - eqVal| + 1)) :=
    hε.trans_le (min_le_right _ _)
  have hden_half : (dt * τ) / 2 < ε + dt * τ := by linarith [(abs_lt.mp hε1).1]
  have hden_pos : 0 < ε + dt * τ := by linarith
  rw [imexRelaxUpdate_sub_eqVal hden_pos.ne' fStar eqVal, abs_mul, abs_div,
    abs_of_pos hden_pos]
  have hdiv : |ε| / (ε + dt * τ) ≤ (2 * |ε|) / (dt * τ) := by
    have h1 : |ε| / (ε + dt * τ) ≤ |ε| / ((dt * τ) / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg ε) (by positivity) hden_half.le
    refine h1.trans_eq ?_
    field_simp
  have hmul1 : (|ε| / (ε + dt * τ)) * |fStar - eqVal| ≤
      ((2 * |ε|) / (dt * τ)) * (|fStar - eqVal| + 1) := by
    refine mul_le_mul hdiv (le_add_of_nonneg_right zero_le_one) (abs_nonneg _) (by positivity)
  have hmul2 : ((2 * |ε|) / (dt * τ)) * (|fStar - eqVal| + 1) < δ := by
    have hpos_fac : 0 < (2 * (|fStar - eqVal| + 1)) / (dt * τ) := by positivity
    have hlt := mul_lt_mul_of_pos_right hε2 hpos_fac
    refine hlt.trans_eq' ?_ |>.trans_eq ?_
    · ring
    · field_simp
  exact hmul1.trans_lt hmul2

end IMEXRelaxationAP

section ClampedStepAndBlockPartition

/-- Local stability-clamped time step $\min(\Delta t_{\mathrm{stab}}, \Delta t_{\max})$. -/
noncomputable def clampedTimeStep (dtStab dtMax : ℝ) : ℝ :=
  min dtStab dtMax

/-- Function-level unfolding of `clampedTimeStep`. -/
lemma clampedTimeStep_def :
    clampedTimeStep = fun dtStab dtMax ↦ min dtStab dtMax := rfl

/-- Pointwise evaluation of `clampedTimeStep`. -/
@[simp, grind =]
lemma clampedTimeStep_apply (dtStab dtMax : ℝ) :
    clampedTimeStep dtStab dtMax = min dtStab dtMax := rfl

/-- Positivity of `clampedTimeStep` when both stability and maximum step bounds are positive. -/
theorem clampedTimeStep_pos {dtStab dtMax : ℝ} (hStab : 0 < dtStab) (hMax : 0 < dtMax) :
    0 < clampedTimeStep dtStab dtMax :=
  lt_min hStab hMax

/-- Upper bound `clampedTimeStep dtStab dtMax ≤ dtStab`. -/
theorem clampedTimeStep_le_stab (dtStab dtMax : ℝ) :
    clampedTimeStep dtStab dtMax ≤ dtStab :=
  min_le_left dtStab dtMax

/-- Upper bound `clampedTimeStep dtStab dtMax ≤ dtMax`. -/
theorem clampedTimeStep_le_max (dtStab dtMax : ℝ) :
    clampedTimeStep dtStab dtMax ≤ dtMax :=
  min_le_right dtStab dtMax

/-- 1-based inclusive start index of rank `rank` in a static load-balanced partition of `work`
items across `Np` processes:
`rank * (work / Np) + min (work % Np) rank + 1`. -/
def blockPartitionStart (work Np rank : ℕ) : ℕ :=
  rank * (work / Np) + min (work % Np) rank + 1

/-- Function-level unfolding of `blockPartitionStart`. -/
lemma blockPartitionStart_def :
    blockPartitionStart = fun work Np rank ↦ rank * (work / Np) + min (work % Np) rank + 1 := rfl

/-- Pointwise evaluation of `blockPartitionStart`. -/
@[grind =]
lemma blockPartitionStart_apply (work Np rank : ℕ) :
    blockPartitionStart work Np rank = rank * (work / Np) + min (work % Np) rank + 1 := rfl

/-- 1-based inclusive end index of rank `rank` in a static load-balanced partition of `work`
items across `Np` processes:
`(rank + 1) * (work / Np) + min (work % Np) (rank + 1)`. -/
def blockPartitionEnd (work Np rank : ℕ) : ℕ :=
  (rank + 1) * (work / Np) + min (work % Np) (rank + 1)

/-- Function-level unfolding of `blockPartitionEnd`. -/
lemma blockPartitionEnd_def :
    blockPartitionEnd = fun work Np rank ↦
      (rank + 1) * (work / Np) + min (work % Np) (rank + 1) := rfl

/-- Pointwise evaluation of `blockPartitionEnd`. -/
@[grind =]
lemma blockPartitionEnd_apply (work Np rank : ℕ) :
    blockPartitionEnd work Np rank =
      (rank + 1) * (work / Np) + min (work % Np) (rank + 1) := rfl

/-- Number of items assigned to rank `rank` in a static load-balanced partition of `work` items
across `Np` processes: `blockPartitionEnd work Np rank + 1 - blockPartitionStart work Np rank`. -/
def blockPartitionSize (work Np rank : ℕ) : ℕ :=
  blockPartitionEnd work Np rank + 1 - blockPartitionStart work Np rank

/-- Function-level unfolding of `blockPartitionSize`. -/
lemma blockPartitionSize_def :
    blockPartitionSize = fun work Np rank ↦
      blockPartitionEnd work Np rank + 1 - blockPartitionStart work Np rank := rfl

/-- Pointwise evaluation of `blockPartitionSize`. -/
@[grind =]
lemma blockPartitionSize_apply (work Np rank : ℕ) :
    blockPartitionSize work Np rank =
      blockPartitionEnd work Np rank + 1 - blockPartitionStart work Np rank := rfl

/-- Exact load-balanced block size formula: rank `rank` receives `work / Np + 1` items if
`rank < work % Np` and `work / Np` items otherwise. -/
theorem blockPartitionSize_eq (work Np rank : ℕ) :
    blockPartitionSize work Np rank = work / Np + if rank < work % Np then 1 else 0 := by
  rw [blockPartitionSize_apply, blockPartitionEnd_apply, blockPartitionStart_apply]
  generalize work / Np = q
  generalize work % Np = m
  have hmul : (rank + 1) * q = rank * q + q := by ring
  rw [hmul]
  rcases lt_or_ge rank m with hlt | hge
  · rw [ite_eq_left hlt, min_eq_right hlt.le, min_eq_right hlt]
    omega
  · rw [ite_eq_right (not_lt.mpr hge), min_eq_left hge,
      min_eq_left (hge.trans (Nat.le_succ rank))]
    omega

/-- Well-formedness bound `blockPartitionStart work Np rank ≤ blockPartitionEnd work Np rank + 1`
ensuring that every rank interval has non-negative length (empty iff `end + 1 = start`). -/
theorem blockPartitionStart_le_succ_blockPartitionEnd (work Np rank : ℕ) :
    blockPartitionStart work Np rank ≤ blockPartitionEnd work Np rank + 1 := by
  rw [blockPartitionStart_apply, blockPartitionEnd_apply]
  have hmul : rank * (work / Np) ≤ (rank + 1) * (work / Np) :=
    Nat.mul_le_mul_right (work / Np) (Nat.le_succ rank)
  have hmin : min (work % Np) rank ≤ min (work % Np) (rank + 1) :=
    min_le_min_left (work % Np) (Nat.le_succ rank)
  omega

/-- Inter-rank contiguity: the start index of rank `rank + 1` equals one plus the end index of
rank `rank`. -/
theorem blockPartitionStart_succ (work Np rank : ℕ) :
    blockPartitionStart work Np (rank + 1) = blockPartitionEnd work Np rank + 1 := rfl

/-- Initial-rank boundary condition: rank `0` starts at index `1`. -/
theorem blockPartitionStart_zero (work Np : ℕ) :
    blockPartitionStart work Np 0 = 1 := by
  simp only [blockPartitionStart_apply, zero_mul, Nat.min_zero, add_zero]

/-- Final-rank boundary condition: when `rank + 1 = Np`, rank `rank` ends at `work`. -/
theorem blockPartitionEnd_last (work Np rank : ℕ) (h : rank + 1 = Np) :
    blockPartitionEnd work Np rank = work := by
  have hNp : 0 < Np := h ▸ Nat.succ_pos rank
  rw [blockPartitionEnd_apply, h, min_eq_left (Nat.mod_lt work hNp).le, Nat.div_add_mod]

private lemma blockPartitionStart_mono (work Np : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    blockPartitionStart work Np r₁ ≤ blockPartitionStart work Np r₂ := by
  rw [blockPartitionStart_apply, blockPartitionStart_apply]
  have hmul : r₁ * (work / Np) ≤ r₂ * (work / Np) := Nat.mul_le_mul_right (work / Np) hr
  have hmin : min (work % Np) r₁ ≤ min (work % Np) r₂ := min_le_min_left (work % Np) hr
  omega

private lemma blockPartitionEnd_mono (work Np : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    blockPartitionEnd work Np r₁ ≤ blockPartitionEnd work Np r₂ := by
  rw [blockPartitionEnd_apply, blockPartitionEnd_apply]
  have hmul : (r₁ + 1) * (work / Np) ≤ (r₂ + 1) * (work / Np) :=
    Nat.mul_le_mul_right (work / Np) (Nat.succ_le_succ hr)
  have hmin : min (work % Np) (r₁ + 1) ≤ min (work % Np) (r₂ + 1) :=
    min_le_min_left (work % Np) (Nat.succ_le_succ hr)
  omega

private lemma biUnion_Icc_blockPartition_succ (work Np m : ℕ) :
    (Finset.range (m + 1)).biUnion
        (fun r ↦ Finset.Icc (blockPartitionStart work Np r) (blockPartitionEnd work Np r)) =
      Finset.Icc 1 (blockPartitionEnd work Np m) := by
  induction m with
  | zero =>
    ext x
    simp only [Nat.zero_add, Finset.mem_biUnion, Finset.mem_range, Nat.lt_one_iff,
      exists_eq_left, blockPartitionStart_zero]
  | succ m ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm, ih,
      blockPartitionStart_succ]
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    have hend : blockPartitionEnd work Np m ≤ blockPartitionEnd work Np (m + 1) :=
      blockPartitionEnd_mono work Np (Nat.le_succ m)
    omega

/-- Exhaustive interval coverage: for any `0 < Np`, the union of the per-rank closed intervals
`Finset.Icc (blockPartitionStart work Np r) (blockPartitionEnd work Np r)` over
`r ∈ Finset.range Np` equals `Finset.Icc 1 work`. -/
theorem biUnion_Icc_blockPartition (work : ℕ) {Np : ℕ} (hNp : 0 < Np) :
    (Finset.range Np).biUnion
        (fun r ↦ Finset.Icc (blockPartitionStart work Np r) (blockPartitionEnd work Np r)) =
      Finset.Icc 1 work := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNp.ne'
  rw [biUnion_Icc_blockPartition_succ, blockPartitionEnd_last work (m + 1) m rfl]

/-- Pairwise disjointness of the per-rank intervals
`Finset.Icc (blockPartitionStart work Np r) (blockPartitionEnd work Np r)` over
`r ∈ (Finset.range Np : Set ℕ)`. -/
theorem pairwiseDisjoint_Icc_blockPartition (work Np : ℕ) :
    (Finset.range Np : Set ℕ).PairwiseDisjoint
      (fun r ↦ Finset.Icc (blockPartitionStart work Np r) (blockPartitionEnd work Np r)) := by
  intro r₁ _ r₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Icc] at hx1 hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : blockPartitionEnd work Np r₁ + 1 ≤ blockPartitionStart work Np r₂ := by
      rw [← blockPartitionStart_succ work Np r₁]
      exact blockPartitionStart_mono work Np (Nat.succ_le_of_lt hlt)
    omega
  · have hstep : blockPartitionEnd work Np r₂ + 1 ≤ blockPartitionStart work Np r₁ := by
      rw [← blockPartitionStart_succ work Np r₂]
      exact blockPartitionStart_mono work Np (Nat.succ_le_of_lt hgt)
    omega

/-- Total work conservation: for any `0 < Np`, the sum of `blockPartitionSize work Np r` over
`r ∈ Finset.range Np` equals `work`. -/
theorem sum_blockPartitionSize (work : ℕ) {Np : ℕ} (hNp : 0 < Np) :
    ∑ r ∈ Finset.range Np, blockPartitionSize work Np r = work := by
  have hcard := congrArg Finset.card (biUnion_Icc_blockPartition work hNp)
  rw [Finset.card_biUnion (pairwiseDisjoint_Icc_blockPartition work Np), Nat.card_Icc] at hcard
  simpa only [Nat.card_Icc, blockPartitionSize_apply, Nat.add_sub_cancel] using hcard

end ClampedStepAndBlockPartition

end NumericalAnalysis
