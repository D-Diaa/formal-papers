module

public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.NumberTheory.Additive.FibonacciPartition.Asymptotics

import PaperLib.NumberTheory.Additive.FibonacciPartition.Stockmeyer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Higher Moments of the Fibonacci Partition Function

This module develops Sanna's transfer-matrix theory (2025) for the $k$-th power moments
$$M_k(H) = \sum_{n=0}^{H} R(n)^k \qquad (k \ge 1,\ H \ge 0)$$
of the Fibonacci partition function $R(n)$ (`PaperLib.Nat.fibPartition`).

Working over the three-block state space
`PaperLib.Nat.FibMomentState k := Fin (k + 1) ⊕ Fin k ⊕ Fin (k + 1)` of dimension $3k + 2$, we
construct the nonnegative transfer matrix `PaperLib.Nat.fibPartitionMomentMatrix k`, prove that it
maps the joint bounded-partition moment vector `PaperLib.Nat.fibPartitionMomentVec k m` to
`PaperLib.Nat.fibPartitionMomentVec k (m + 1)` using the one-step and two-step transition
identities from `PaperLib.NumberTheory.Additive.FibonacciPartition.Stockmeyer`, and verify
uniformly for every $k \in \mathbb{N}$ that `(PaperLib.Nat.fibPartitionMomentMatrix k) ^ 6` has
strictly positive entries. Quantitative Perron–Frobenius power convergence then yields
$M_k(F_{m+2} - 1) \asymp_k e_k^m$, where $e_k := \rho(T_k)$ is the Perron root
`PaperLib.Nat.fibPartitionMomentGrowth k`. Combining this with Stockmeyer's theorem establishes
$\varphi^{k/2} \le e_k \le \varphi^{1 + k/2}$ for all $k \in \mathbb{N}$, hence $e_k > 1$ for
$k \ge 1$, $e_k^{1/k} \to \sqrt{\varphi}$ as $k \to \infty$, and
$M_k(H) \asymp_k H^{(\log e_k) / \log \varphi}$ for all $k \ge 1$ and $H \ge 1$.

## Main declarations

* `PaperLib.Nat.fibPartitionMoment`, `PaperLib.Nat.fibPartitionMoment_def`,
  `PaperLib.Nat.fibPartitionMoment_zero_right`, `PaperLib.Nat.fibPartitionMoment_succ`,
  `PaperLib.Nat.fibPartitionMoment_mono`, `PaperLib.Nat.fibPartitionMoment_pos`,
  `PaperLib.Nat.fibPartitionMoment_one`, `PaperLib.Nat.fibPartitionMoment_zero_left`: the $k$-th
  moment summatory function $M_k(H)$ and its basic API.
* `PaperLib.Nat.FibMomentState`, `PaperLib.Nat.fibPartitionMomentMatrix`,
  `PaperLib.Nat.fibPartitionMomentMatrix_nonneg`, `PaperLib.Nat.fibPartitionMomentGrowth`,
  `PaperLib.Nat.fibPartitionMomentMatrix_pow_six_pos`,
  `PaperLib.Nat.isPrimitive_fibPartitionMomentMatrix`,
  `PaperLib.Nat.isIrreducible_fibPartitionMomentMatrix`,
  `PaperLib.Nat.fibPartitionMomentGrowth_pos`: the $(3k + 2) \times (3k + 2)$ Sanna transfer
  matrix, strict positivity at power $6$, primitivity, and its Perron root $e_k$ for all
  $k \in \mathbb{N}$.
* `PaperLib.Nat.fibPartitionMomentVec`, `PaperLib.Nat.fibPartitionMomentVec_inl`,
  `PaperLib.Nat.fibPartitionMomentVec_inr_inl`, `PaperLib.Nat.fibPartitionMomentVec_inr_inr`,
  `PaperLib.Nat.fibPartitionMomentVec_nonneg`, `PaperLib.Nat.fibPartitionMomentVec_zero_top`,
  `PaperLib.Nat.fibPartitionMomentVec_top_eq_fibPartitionMoment`,
  `PaperLib.Nat.fibPartitionMomentMatrix_mulVec_fibPartitionMomentVec`,
  `PaperLib.Nat.fibPartitionMomentMatrix_pow_mulVec_fibPartitionMomentVec`,
  `PaperLib.Nat.fibPartitionMoment_fib_sub_one_asymp`: the bounded-partition moment vector, its
  block and top-entry API, one-step and $m$-step transfer recurrences, and two-sided exponential
  asymptotics along Fibonacci cutoffs $F_{m+2} - 1$.
* `PaperLib.Nat.goldenRatio_pow_div_two_le_fibPartitionMomentGrowth`,
  `PaperLib.Nat.fibPartitionMomentGrowth_le_goldenRatio`,
  `PaperLib.Nat.one_lt_fibPartitionMomentGrowth`,
  `PaperLib.Nat.tendsto_fibPartitionMomentGrowth_rpow_inv`: Stockmeyer bounds on $e_k$ and Sanna's
  limit $e_k^{1/k} \to \sqrt{\varphi}$.
* `PaperLib.Nat.fibPartitionMoment_asymp_rpow`, `PaperLib.Nat.fibPartitionMoment_isTheta_rpow`:
  Sanna's theorem $M_k(H) \asymp_k H^{(\log e_k) / \log \varphi}$ for all $k \ge 1$ and $H \ge 1$.

## References

* D. A. Klarner, *Partitions of $N$ into Distinct Fibonacci Numbers*, The Fibonacci Quarterly
  **6** (1968), no. 4, 235–244, `doi:10.1080/00150517.1968.12431215`.
* E. Seneta, *Non-negative Matrices and Markov Chains*, Springer New York, 1981,
  `doi:10.1007/0-387-32792-4`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge Mathematical Library, Cambridge University
  Press, 1984, `doi:10.1017/cbo9780511608650`.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  `doi:10.1137/1.9781611971262`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* G. Everest, A. van der Poorten, I. Shparlinski, and T. Ward, *Recurrence Sequences*, American
  Mathematical Society, 2003, `doi:10.1090/surv/104`.
* A. Knopfmacher, R. F. Tichy, S. Wagner, and V. Ziegler, *Graphs, partitions and Fibonacci
  numbers*, Discrete Applied Mathematics **155** (2007), no. 10, 1175–1187,
  `doi:10.1016/j.dam.2006.10.010`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat Asymptotics Filter Matrix Real
open scoped Topology

/-! ### The $k$-th power moment of the Fibonacci partition function -/

/-- The $k$-th power moment $M_k(H) = \sum_{n=0}^{H} R(n)^k$ of the Fibonacci partition
function. -/
def fibPartitionMoment (k H : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (H + 1), fibPartition n ^ k

theorem fibPartitionMoment_def (k H : ℕ) :
    fibPartitionMoment k H = ∑ n ∈ Finset.range (H + 1), fibPartition n ^ k := by
  rfl

@[simp]
theorem fibPartitionMoment_zero_right (k : ℕ) : fibPartitionMoment k 0 = 1 := by
  simp [fibPartitionMoment_def]

/-- One-step recurrence $M_k(H + 1) = M_k(H) + R(H + 1)^k$. -/
theorem fibPartitionMoment_succ (k H : ℕ) :
    fibPartitionMoment k (H + 1) = fibPartitionMoment k H + fibPartition (H + 1) ^ k := by
  simp [fibPartitionMoment_def, Finset.sum_range_succ]

/-- For fixed $k$, `PaperLib.Nat.fibPartitionMoment k` is monotone in $H$. -/
theorem fibPartitionMoment_mono (k : ℕ) : Monotone (fibPartitionMoment k) :=
  monotone_nat_of_le_succ fun H ↦ by
    rw [fibPartitionMoment_succ]
    exact Nat.le_add_right _ _

/-- Every moment $M_k(H)$ is strictly positive. -/
theorem fibPartitionMoment_pos (k H : ℕ) : 0 < fibPartitionMoment k H :=
  calc
    0 < 1 := Nat.zero_lt_one
    _ = fibPartitionMoment k 0 := (fibPartitionMoment_zero_right k).symm
    _ ≤ fibPartitionMoment k H := fibPartitionMoment_mono k (Nat.zero_le H)

/-- At $k = 1$, $M_1(H)$ agrees with the summatory function $A(H)$. -/
@[simp]
theorem fibPartitionMoment_one (H : ℕ) : fibPartitionMoment 1 H = fibPartitionSum H := by
  simp [fibPartitionMoment_def, fibPartitionSum_def]

/-- At $k = 0$, $M_0(H) = H + 1$. -/
@[simp]
theorem fibPartitionMoment_zero_left (H : ℕ) : fibPartitionMoment 0 H = H + 1 := by
  simp [fibPartitionMoment_def]

/-! ### Sanna's moment transfer matrix -/

/-- The $(3k + 2)$-state index type for Sanna's $k$-th moment transfer matrix, encoding blocks
$P_m(a)$ ($0 \le a \le k$), $Q_m(j)$ ($0 \le j < k$), and $R_m(b)$ ($0 \le b \le k$). -/
abbrev FibMomentState (k : ℕ) : Type :=
  Fin (k + 1) ⊕ Fin k ⊕ Fin (k + 1)

/-- Sanna's $(3k + 2) \times (3k + 2)$ nonnegative transfer matrix for the $k$-th moment of the
Fibonacci partition function. -/
def fibPartitionMomentMatrix (k : ℕ) : Matrix (FibMomentState k) (FibMomentState k) ℝ :=
  fun u v ↦ match u, v with
    | Sum.inl a, Sum.inl a' => if a.1 = k ∧ a'.1 = k then 1 else 0
    | Sum.inl a, Sum.inr (Sum.inl j) => if j.1 = a.1 then 1 else 0
    | Sum.inl a, Sum.inr (Sum.inr b) => if b.1 ≤ a.1 then (Nat.choose a.1 b.1 : ℝ) else 0
    | Sum.inr (Sum.inl j), Sum.inl a =>
        if j.1 ≤ a.1 then (Nat.choose (k - j.1) (a.1 - j.1) : ℝ) else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr b) => (Nat.choose k b.1 : ℝ)
    | Sum.inr (Sum.inr b), Sum.inl a => if a.1 = b.1 then 1 else 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => 0

@[simp]
theorem fibPartitionMomentMatrix_inl_inl (k : ℕ) (a a' : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inl a) (Sum.inl a') =
      if a.1 = k ∧ a'.1 = k then 1 else 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inl_inr_inl (k : ℕ) (a : Fin (k + 1)) (j : Fin k) :
    fibPartitionMomentMatrix k (Sum.inl a) (Sum.inr (Sum.inl j)) =
      if j.1 = a.1 then 1 else 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inl_inr_inr (k : ℕ) (a b : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inl a) (Sum.inr (Sum.inr b)) =
      if b.1 ≤ a.1 then (Nat.choose a.1 b.1 : ℝ) else 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inl_inl (k : ℕ) (j : Fin k) (a : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inl j)) (Sum.inl a) =
      if j.1 ≤ a.1 then (Nat.choose (k - j.1) (a.1 - j.1) : ℝ) else 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inl_inr_inl (k : ℕ) (j j' : Fin k) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) = 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inl_inr_inr (k : ℕ) (j : Fin k) (b : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr b)) =
      (Nat.choose k b.1 : ℝ) := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inr_inl (k : ℕ) (b a : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inr b)) (Sum.inl a) =
      if a.1 = b.1 then 1 else 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inr_inr_inl (k : ℕ) (b : Fin (k + 1)) (j : Fin k) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inl j)) = 0 := by rfl

@[simp]
theorem fibPartitionMomentMatrix_inr_inr_inr_inr (k : ℕ) (b b' : Fin (k + 1)) :
    fibPartitionMomentMatrix k (Sum.inr (Sum.inr b)) (Sum.inr (Sum.inr b')) = 0 := by rfl

/-- Every entry of `PaperLib.Nat.fibPartitionMomentMatrix k` is nonnegative. -/
theorem fibPartitionMomentMatrix_nonneg (k : ℕ) (u v : FibMomentState k) :
    0 ≤ fibPartitionMomentMatrix k u v := by
  rcases u with a | j | b <;> rcases v with a' | j' | b' <;>
    dsimp only [fibPartitionMomentMatrix] <;> positivity

/-- Sanna's $k$-th moment growth base $e_k$, defined as the Perron root (spectral radius) of
`PaperLib.Nat.fibPartitionMomentMatrix k`. -/
noncomputable def fibPartitionMomentGrowth (k : ℕ) : ℝ :=
  (fibPartitionMomentMatrix k).perronRoot

theorem fibPartitionMomentGrowth_def (k : ℕ) :
    fibPartitionMomentGrowth k = (fibPartitionMomentMatrix k).perronRoot := by rfl

/-! ### Bounded-partition moment state vector and transfer recurrence -/

/-- The $(3k + 2)$-component bounded-partition moment vector at step $m \in \mathbb{N}$:
- `Sum.inl a`: $P_m(a) = \sum_{n < F_{m+2}} R_{m+2}(n)^a R_{m+3}(F_{m+3} + n)^{k - a}$,
- `Sum.inr (Sum.inl j)`: $Q_m(j) = \sum_{n < F_{m+2}} R_{m+2}(n)^j R_{m+4}(F_{m+4} + n)^{k - j}$,
- `Sum.inr (Sum.inr b)`: $R_m(b) = \sum_{r < F_{m+1}} R_{m+1}(r)^b R_{m+2}(F_{m+2} + r)^{k - b}$.
For every $m$, the top entry `Sum.inl ⟨k, _⟩` equals $M_k(F_{m+2} - 1)$. -/
noncomputable def fibPartitionMomentVec (k m : ℕ) : FibMomentState k → ℝ
  | Sum.inl a =>
      ∑ n ∈ Finset.range (fib (m + 2)),
        (fibPartitionBelow (m + 2) n : ℝ) ^ a.1 *
          (fibPartitionBelow (m + 3) (fib (m + 3) + n) : ℝ) ^ (k - a.1)
  | Sum.inr (Sum.inl j) =>
      ∑ n ∈ Finset.range (fib (m + 2)),
        (fibPartitionBelow (m + 2) n : ℝ) ^ j.1 *
          (fibPartitionBelow (m + 4) (fib (m + 4) + n) : ℝ) ^ (k - j.1)
  | Sum.inr (Sum.inr b) =>
      ∑ r ∈ Finset.range (fib (m + 1)),
        (fibPartitionBelow (m + 1) r : ℝ) ^ b.1 *
          (fibPartitionBelow (m + 2) (fib (m + 2) + r) : ℝ) ^ (k - b.1)

@[simp]
theorem fibPartitionMomentVec_inl (k m : ℕ) (a : Fin (k + 1)) :
    fibPartitionMomentVec k m (Sum.inl a) = ∑ n ∈ Finset.range (fib (m + 2)),
      (fibPartitionBelow (m + 2) n : ℝ) ^ a.1 *
        (fibPartitionBelow (m + 3) (fib (m + 3) + n) : ℝ) ^ (k - a.1) := by rfl

@[simp]
theorem fibPartitionMomentVec_inr_inl (k m : ℕ) (j : Fin k) :
    fibPartitionMomentVec k m (Sum.inr (Sum.inl j)) = ∑ n ∈ Finset.range (fib (m + 2)),
      (fibPartitionBelow (m + 2) n : ℝ) ^ j.1 *
        (fibPartitionBelow (m + 4) (fib (m + 4) + n) : ℝ) ^ (k - j.1) := by rfl

@[simp]
theorem fibPartitionMomentVec_inr_inr (k m : ℕ) (b : Fin (k + 1)) :
    fibPartitionMomentVec k m (Sum.inr (Sum.inr b)) = ∑ r ∈ Finset.range (fib (m + 1)),
      (fibPartitionBelow (m + 1) r : ℝ) ^ b.1 *
        (fibPartitionBelow (m + 2) (fib (m + 2) + r) : ℝ) ^ (k - b.1) := by rfl

/-- Every component of `PaperLib.Nat.fibPartitionMomentVec k m` is nonnegative. -/
theorem fibPartitionMomentVec_nonneg (k m : ℕ) (u : FibMomentState k) :
    0 ≤ fibPartitionMomentVec k m u := by
  rcases u with a | j | b <;> exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- At step $m = 0$, the top component $P_0(k)$ of `PaperLib.Nat.fibPartitionMomentVec k 0` equals
$1$. -/
theorem fibPartitionMomentVec_zero_top (k : ℕ) :
    fibPartitionMomentVec k 0 (Sum.inl ⟨k, Nat.lt_succ_self k⟩) = 1 := by
  simp [show fib 2 = 1 by decide]

/-- For every $k, m \in \mathbb{N}$, the top component $P_m(k)$ of
`PaperLib.Nat.fibPartitionMomentVec k m` equals the $k$-th power moment $M_k(F_{m+2} - 1)$. -/
theorem fibPartitionMomentVec_top_eq_fibPartitionMoment (k m : ℕ) :
    fibPartitionMomentVec k m (Sum.inl ⟨k, Nat.lt_succ_self k⟩) =
      (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) := by
  have hpos : 1 ≤ fib (m + 2) := fib_pos.mpr (by omega)
  have hadd : fib (m + 2) - 1 + 1 = fib (m + 2) := by omega
  simp only [fibPartitionMomentVec_inl, Nat.sub_self, pow_zero, mul_one]
  rw [fibPartitionMoment_def, hadd, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Nat.cast_pow, fibPartitionBelow_eq_fibPartition (Finset.mem_range.mp hn)]

private lemma sum_range_fib_add_three_split {f : ℕ → ℝ} (m : ℕ) :
    ∑ n ∈ Finset.range (fib (m + 3)), f n =
      (∑ n ∈ Finset.range (fib (m + 2)), f n) +
        ∑ r ∈ Finset.range (fib (m + 1)), f (fib (m + 2) + r) := by
  have hrec : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  rw [show fib (m + 3) = fib (m + 2) + fib (m + 1) by omega, Finset.sum_range_add]

private lemma sum_fib_binom_pow (x y : ℝ) (a k : ℕ) (hak : a ≤ k) :
    (x + y) ^ a * y ^ (k - a) =
      ∑ b : Fin (k + 1),
        (if b.1 ≤ a then (Nat.choose a b.1 : ℝ) else 0) * (x ^ b.1 * y ^ (k - b.1)) := by
  rw [add_pow, Finset.sum_mul]
  calc
    ∑ b ∈ Finset.range (a + 1), x ^ b * y ^ (a - b) * (Nat.choose a b : ℝ) * y ^ (k - a)
        = ∑ b ∈ Finset.range (a + 1),
            (Nat.choose a b : ℝ) * (x ^ b * (y ^ (a - b) * y ^ (k - a))) :=
          Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ b ∈ Finset.range (a + 1),
          (Nat.choose a b : ℝ) * (x ^ b * y ^ (k - b)) := by
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [← pow_add, show a - b + (k - a) = k - b by omega]
    _ = ∑ b ∈ Finset.range (k + 1),
          (if b ≤ a then (Nat.choose a b : ℝ) else 0) * (x ^ b * y ^ (k - b)) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext b
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
    _ = ∑ b : Fin (k + 1),
          (if b.1 ≤ a then (Nat.choose a b.1 : ℝ) else 0) * (x ^ b.1 * y ^ (k - b.1)) :=
        (Fin.sum_univ_eq_sum_range
          (fun b ↦ (if b ≤ a then (Nat.choose a b : ℝ) else 0) * (x ^ b * y ^ (k - b)))
          (k + 1)).symm

private lemma sum_fib_binom_right_pow (x y : ℝ) (j k : ℕ) (hjk : j < k) :
    x ^ j * (x + y) ^ (k - j) =
      ∑ a : Fin (k + 1),
        (if j ≤ a.1 then (Nat.choose (k - j) (a.1 - j) : ℝ) else 0) *
          (x ^ a.1 * y ^ (k - a.1)) := by
  rw [add_pow, Finset.mul_sum]
  let e : ℕ ↪ ℕ := ⟨fun t ↦ j + t, add_right_injective j⟩
  calc
    ∑ t ∈ Finset.range (k - j + 1), x ^ j * (x ^ t * y ^ (k - j - t) * (Nat.choose (k - j) t : ℝ))
        = ∑ t ∈ Finset.range (k - j + 1),
            (Nat.choose (k - j) t : ℝ) * (x ^ (j + t) * y ^ (k - (j + t))) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [show k - j - t = k - (j + t) by omega, pow_add]
          ring
    _ = ∑ a ∈ (Finset.range (k - j + 1)).map e,
          (Nat.choose (k - j) (a - j) : ℝ) * (x ^ a * y ^ (k - a)) := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun t _ ↦ by simp [e]
    _ = ∑ a ∈ (Finset.range (k + 1)).filter (fun a ↦ j ≤ a),
          (Nat.choose (k - j) (a - j) : ℝ) * (x ^ a * y ^ (k - a)) := by
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext a
          simp only [Finset.mem_map, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨t, ht, rfl⟩
            change j + t < k + 1 ∧ j ≤ j + t
            omega
          · rintro ⟨ha, hja⟩
            exact ⟨a - j, by omega, Nat.add_sub_of_le hja⟩
    _ = ∑ a ∈ Finset.range (k + 1),
          (if j ≤ a then (Nat.choose (k - j) (a - j) : ℝ) else 0) * (x ^ a * y ^ (k - a)) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    _ = ∑ a : Fin (k + 1),
          (if j ≤ a.1 then (Nat.choose (k - j) (a.1 - j) : ℝ) else 0) *
            (x ^ a.1 * y ^ (k - a.1)) :=
        (Fin.sum_univ_eq_sum_range
          (fun a ↦ (if j ≤ a then (Nat.choose (k - j) (a - j) : ℝ) else 0) *
            (x ^ a * y ^ (k - a)))
          (k + 1)).symm

private lemma sum_fib_binom_full_pow (x y : ℝ) (j k : ℕ) (hjk : j < k) :
    (x + y) ^ j * (x + y) ^ (k - j) =
      ∑ b : Fin (k + 1), (Nat.choose k b.1 : ℝ) * (x ^ b.1 * y ^ (k - b.1)) := by
  rw [← pow_add, show j + (k - j) = k by omega, add_pow,
    ← Fin.sum_univ_eq_sum_range (n := k + 1)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma mulVec_row_inl (k m : ℕ) (a : Fin (k + 1)) :
    (fibPartitionMomentMatrix k *ᵥ fibPartitionMomentVec k m) (Sum.inl a) =
      fibPartitionMomentVec k (m + 1) (Sum.inl a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fibPartitionMomentMatrix_inl_inl, fibPartitionMomentMatrix_inl_inr_inl,
    fibPartitionMomentMatrix_inl_inr_inr]
  have hblock1 :
      ∑ a' : Fin (k + 1),
        (if a.1 = k ∧ a'.1 = k then (1 : ℝ) else 0) * fibPartitionMomentVec k m (Sum.inl a') =
        if a.1 = k then fibPartitionMomentVec k m (Sum.inl ⟨k, Nat.lt_succ_self k⟩) else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    by_cases hak : a.1 = k
    · simp only [hak, true_and, ↓reduceIte]
      have hsub :
          (Finset.univ.sum fun a' : Fin (k + 1) ↦
            if a'.1 = k then fibPartitionMomentVec k m (Sum.inl a') else 0) =
          Finset.univ.sum fun a' : Fin (k + 1) ↦
            if a' = ⟨k, Nat.lt_succ_self k⟩ then fibPartitionMomentVec k m (Sum.inl a') else 0 :=
        Finset.sum_congr rfl fun a' _ ↦ by
          by_cases h : a'.1 = k
          · have heq : a' = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext h
            simp [heq]
          · have hne : a' ≠ ⟨k, Nat.lt_succ_self k⟩ := fun heq ↦ h (congrArg Fin.val heq)
            simp [h, hne]
      rw [hsub, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    · simp [hak]
  have hblock2 :
      ∑ j : Fin k,
        (if j.1 = a.1 then (1 : ℝ) else 0) * fibPartitionMomentVec k m (Sum.inr (Sum.inl j)) =
        if h : a.1 < k then fibPartitionMomentVec k m (Sum.inr (Sum.inl ⟨a.1, h⟩)) else 0 := by
    simp only [ite_mul, one_mul, zero_mul]
    by_cases h : a.1 < k
    · rw [dite_eq_left h]
      have hsub :
          (Finset.univ.sum fun j : Fin k ↦
            if j.1 = a.1 then fibPartitionMomentVec k m (Sum.inr (Sum.inl j)) else 0) =
          Finset.univ.sum fun j : Fin k ↦
            if j = ⟨a.1, h⟩ then fibPartitionMomentVec k m (Sum.inr (Sum.inl j)) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j.1 = a.1
          · have heq : j = ⟨a.1, h⟩ := Fin.ext hj
            simp [heq]
          · have hne : j ≠ ⟨a.1, h⟩ := fun heq ↦ hj (congrArg Fin.val heq)
            simp [hj, hne]
      rw [hsub, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    · rw [dite_eq_right h]
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have htail1 :
      (if a.1 = k then fibPartitionMomentVec k m (Sum.inl ⟨k, Nat.lt_succ_self k⟩) else 0) +
        (if h : a.1 < k then fibPartitionMomentVec k m (Sum.inr (Sum.inl ⟨a.1, h⟩)) else 0) =
      ∑ n ∈ Finset.range (fib (m + 2)),
        (fibPartitionBelow (m + 3) n : ℝ) ^ a.1 *
          (fibPartitionBelow (m + 4) (fib (m + 4) + n) : ℝ) ^ (k - a.1) := by
    by_cases hak : a.1 = k
    · have hnot : ¬ a.1 < k := by omega
      rw [ite_eq_left hak, dite_eq_right hnot, add_zero]
      simp only [fibPartitionMomentVec, hak, Nat.sub_self, pow_zero, mul_one]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [fibPartitionBelow_succ_lt (m := m + 1) (Finset.mem_range.mp hn)]
    · have hlt : a.1 < k := by omega
      rw [ite_eq_right hak, zero_add, dite_eq_left hlt]
      simp only [fibPartitionMomentVec]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [fibPartitionBelow_succ_lt (m := m + 1) (Finset.mem_range.mp hn)]
  have htail2 :
      ∑ b : Fin (k + 1),
        (if b.1 ≤ a.1 then (Nat.choose a.1 b.1 : ℝ) else 0) *
          fibPartitionMomentVec k m (Sum.inr (Sum.inr b)) =
      ∑ r ∈ Finset.range (fib (m + 1)),
        (fibPartitionBelow (m + 3) (fib (m + 2) + r) : ℝ) ^ a.1 *
          (fibPartitionBelow (m + 4) (fib (m + 4) + (fib (m + 2) + r)) : ℝ) ^ (k - a.1) := by
    simp only [fibPartitionMomentVec_inr_inr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    rw [fibPartitionBelow_add_two_fib_add_lt (m := m) hr_lt,
      fibPartitionBelow_add_three_fib_add_two (m := m) hr_lt]
    push_cast
    rw [sum_fib_binom_pow _ _ a.1 k (Nat.lt_succ_iff.mp a.2)]
  rw [hblock1, hblock2, ← add_assoc, htail1, htail2]
  simpa only [fibPartitionMomentVec_inl] using (sum_range_fib_add_three_split (m := m)
    (f := fun n ↦ (fibPartitionBelow (m + 3) n : ℝ) ^ a.1 *
      (fibPartitionBelow (m + 4) (fib (m + 4) + n) : ℝ) ^ (k - a.1))).symm

private lemma mulVec_row_inr_inl (k m : ℕ) (j : Fin k) :
    (fibPartitionMomentMatrix k *ᵥ fibPartitionMomentVec k m) (Sum.inr (Sum.inl j)) =
      fibPartitionMomentVec k (m + 1) (Sum.inr (Sum.inl j)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fibPartitionMomentMatrix_inr_inl_inl, fibPartitionMomentMatrix_inr_inl_inr_inl,
    fibPartitionMomentMatrix_inr_inl_inr_inr, zero_mul, Finset.sum_const_zero]
  have hpart1 :
      ∑ a : Fin (k + 1),
        (if j.1 ≤ a.1 then (Nat.choose (k - j.1) (a.1 - j.1) : ℝ) else 0) *
          fibPartitionMomentVec k m (Sum.inl a) =
      ∑ n ∈ Finset.range (fib (m + 2)),
        (fibPartitionBelow (m + 3) n : ℝ) ^ j.1 *
          (fibPartitionBelow (m + 5) (fib (m + 5) + n) : ℝ) ^ (k - j.1) := by
    simp only [fibPartitionMomentVec_inl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt := Finset.mem_range.mp hn
    rw [fibPartitionBelow_succ_lt (m := m + 1) hn_lt,
      fibPartitionBelow_add_three_fib_add (m := m + 1) hn_lt]
    push_cast
    rw [sum_fib_binom_right_pow _ _ j.1 k j.2]
  have hpart2 :
      ∑ b : Fin (k + 1),
        (Nat.choose k b.1 : ℝ) * fibPartitionMomentVec k m (Sum.inr (Sum.inr b)) =
      ∑ r ∈ Finset.range (fib (m + 1)),
        (fibPartitionBelow (m + 3) (fib (m + 2) + r) : ℝ) ^ j.1 *
          (fibPartitionBelow (m + 5) (fib (m + 5) + (fib (m + 2) + r)) : ℝ) ^ (k - j.1) := by
    simp only [fibPartitionMomentVec_inr_inr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    rw [fibPartitionBelow_add_two_fib_add_lt (m := m) hr_lt,
      fibPartitionBelow_add_four_fib_add_two (m := m) hr_lt]
    push_cast
    rw [sum_fib_binom_full_pow _ _ j.1 k j.2]
  rw [zero_add, hpart1, hpart2]
  simpa only [fibPartitionMomentVec_inr_inl] using (sum_range_fib_add_three_split (m := m)
    (f := fun n ↦ (fibPartitionBelow (m + 3) n : ℝ) ^ j.1 *
      (fibPartitionBelow (m + 5) (fib (m + 5) + n) : ℝ) ^ (k - j.1))).symm

private lemma mulVec_row_inr_inr (k m : ℕ) (b : Fin (k + 1)) :
    (fibPartitionMomentMatrix k *ᵥ fibPartitionMomentVec k m) (Sum.inr (Sum.inr b)) =
      fibPartitionMomentVec k (m + 1) (Sum.inr (Sum.inr b)) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fibPartitionMomentMatrix_inr_inr_inl, fibPartitionMomentMatrix_inr_inr_inr_inl,
    fibPartitionMomentMatrix_inr_inr_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]
  have hsub :
      (Finset.univ.sum fun a : Fin (k + 1) ↦
        (if a.1 = b.1 then (1 : ℝ) else 0) * fibPartitionMomentVec k m (Sum.inl a)) =
      Finset.univ.sum fun a : Fin (k + 1) ↦
        if a = b then fibPartitionMomentVec k m (Sum.inl a) else 0 :=
    Finset.sum_congr rfl fun a _ ↦ by
      by_cases h : a.1 = b.1
      · simp [Fin.ext h]
      · have hne : a ≠ b := fun heq ↦ h (congrArg Fin.val heq)
        simp [h, hne]
  rw [hsub, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rfl

/-- Sanna's transfer identity: multiplying `PaperLib.Nat.fibPartitionMomentVec k m` on the left by
`PaperLib.Nat.fibPartitionMomentMatrix k` yields `PaperLib.Nat.fibPartitionMomentVec k (m + 1)`
for every $k, m \in \mathbb{N}$. -/
theorem fibPartitionMomentMatrix_mulVec_fibPartitionMomentVec (k m : ℕ) :
    fibPartitionMomentMatrix k *ᵥ fibPartitionMomentVec k m =
      fibPartitionMomentVec k (m + 1) := by
  ext u
  rcases u with a | j | b
  · exact mulVec_row_inl k m a
  · exact mulVec_row_inr_inl k m j
  · exact mulVec_row_inr_inr k m b

/-- Iterated transfer identity: $T_k^m v_0^{(k)} = v_m^{(k)}$ for all $k, m \in \mathbb{N}$. -/
theorem fibPartitionMomentMatrix_pow_mulVec_fibPartitionMomentVec (k m : ℕ) :
    (fibPartitionMomentMatrix k ^ m) *ᵥ fibPartitionMomentVec k 0 =
      fibPartitionMomentVec k m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [_root_.pow_succ', ← mulVec_mulVec, ih,
      fibPartitionMomentMatrix_mulVec_fibPartitionMomentVec]

/-! ### Uniform primitivity of the Sanna transfer matrix -/

private lemma pow_three_pos_of_steps {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u a b v : ι}
    (h1 : 0 < A u a) (h2 : 0 < A a b) (h3 : 0 < A b v) :
    0 < (A ^ 3) u v := by
  have h12 : 0 < (A ^ 2) u b :=
    pow_apply_add_pos_of_pos hA (m := 1) (n := 1) (by simpa using h1) (by simpa using h2)
  exact pow_apply_add_pos_of_pos hA (m := 2) (n := 1) h12 (by simpa using h3)

private lemma fibPartitionMomentMatrix_pow_three_to_top_pos {k : ℕ} (u : FibMomentState k) :
    0 < (fibPartitionMomentMatrix k ^ 3) u (Sum.inl ⟨k, Nat.lt_succ_self k⟩) := by
  set T := fibPartitionMomentMatrix k
  set top : FibMomentState k := Sum.inl ⟨k, Nat.lt_succ_self k⟩
  have hnn := fibPartitionMomentMatrix_nonneg k
  have htop_top : 0 < T top top := by simp [T, top]
  rcases u with a | j | b
  · by_cases hak : a.1 = k
    · have ha : Sum.inl a = top := congrArg Sum.inl (Fin.ext hak)
      rw [ha]
      exact pow_three_pos_of_steps hnn htop_top htop_top htop_top
    · have ha_lt : a.1 < k := by omega
      set j : FibMomentState k := Sum.inr (Sum.inl ⟨a.1, ha_lt⟩)
      have h1 : 0 < T (Sum.inl a) j := by simp [T, j]
      have h2 : 0 < T j top := by simp [T, j, top, ha_lt.le]
      exact pow_three_pos_of_steps hnn h1 h2 htop_top
  · have h1 : 0 < T (Sum.inr (Sum.inl j)) top := by simp [T, top, j.2.le]
    exact pow_three_pos_of_steps hnn h1 htop_top htop_top
  · by_cases hbk : b.1 = k
    · have h1 : 0 < T (Sum.inr (Sum.inr b)) top := by simp [T, top, hbk]
      exact pow_three_pos_of_steps hnn h1 htop_top htop_top
    · have hb_lt : b.1 < k := by omega
      have h1 : 0 < T (Sum.inr (Sum.inr b)) (Sum.inl b) := by simp [T]
      set j : FibMomentState k := Sum.inr (Sum.inl ⟨b.1, hb_lt⟩)
      have h2 : 0 < T (Sum.inl b) j := by simp [T, j]
      have h3 : 0 < T j top := by simp [T, j, top, hb_lt.le]
      exact pow_three_pos_of_steps hnn h1 h2 h3

private lemma fibPartitionMomentMatrix_pow_three_from_top_pos {k : ℕ}
    (v : FibMomentState k) :
    0 < (fibPartitionMomentMatrix k ^ 3) (Sum.inl ⟨k, Nat.lt_succ_self k⟩) v := by
  set T := fibPartitionMomentMatrix k
  set top : FibMomentState k := Sum.inl ⟨k, Nat.lt_succ_self k⟩
  have hnn := fibPartitionMomentMatrix_nonneg k
  have htop_top : 0 < T top top := by simp [T, top]
  rcases v with a | j | b
  · have h2 : 0 < T top (Sum.inr (Sum.inr a)) := by
      dsimp only [T, top]
      rw [fibPartitionMomentMatrix_inl_inr_inr, ite_eq_left (Nat.lt_succ_iff.mp a.2)]
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp a.2)
    have h3 : 0 < T (Sum.inr (Sum.inr a)) (Sum.inl a) := by simp [T]
    exact pow_three_pos_of_steps hnn htop_top h2 h3
  · set a : Fin (k + 1) := ⟨j.1, by omega⟩
    have h1 : 0 < T top (Sum.inr (Sum.inr a)) := by
      dsimp only [T, top]
      rw [fibPartitionMomentMatrix_inl_inr_inr, ite_eq_left (Nat.lt_succ_iff.mp a.2)]
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp a.2)
    have h2 : 0 < T (Sum.inr (Sum.inr a)) (Sum.inl a) := by simp [T, a]
    have h3 : 0 < T (Sum.inl a) (Sum.inr (Sum.inl j)) := by simp [T, a]
    exact pow_three_pos_of_steps hnn h1 h2 h3
  · have h3 : 0 < T top (Sum.inr (Sum.inr b)) := by
      dsimp only [T, top]
      rw [fibPartitionMomentMatrix_inl_inr_inr, ite_eq_left (Nat.lt_succ_iff.mp b.2)]
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp b.2)
    exact pow_three_pos_of_steps hnn htop_top htop_top h3

/-- For every $k \in \mathbb{N}$ and all states $u, v \in \mathrm{FibMomentState}\ k$, the sixth
power of Sanna's transfer matrix has strictly positive entry $(T_k^6)_{uv} > 0$. -/
theorem fibPartitionMomentMatrix_pow_six_pos (k : ℕ) (u v : FibMomentState k) :
    0 < (fibPartitionMomentMatrix k ^ 6) u v :=
  pow_apply_add_pos_of_pos (fibPartitionMomentMatrix_nonneg k)
    (fibPartitionMomentMatrix_pow_three_to_top_pos u)
    (fibPartitionMomentMatrix_pow_three_from_top_pos v)

/-- For every $k \in \mathbb{N}$, Sanna's transfer matrix `PaperLib.Nat.fibPartitionMomentMatrix k`
is primitive, with $(T_k^6)_{uv} > 0$ for all states $u, v$. -/
theorem isPrimitive_fibPartitionMomentMatrix (k : ℕ) :
    (fibPartitionMomentMatrix k).IsPrimitive :=
  ⟨fibPartitionMomentMatrix_nonneg k, 6, by omega, fibPartitionMomentMatrix_pow_six_pos k⟩

/-- For every $k \in \mathbb{N}$, Sanna's transfer matrix `PaperLib.Nat.fibPartitionMomentMatrix k`
is irreducible. -/
theorem isIrreducible_fibPartitionMomentMatrix (k : ℕ) :
    (fibPartitionMomentMatrix k).IsIrreducible :=
  (isPrimitive_fibPartitionMomentMatrix k).isIrreducible

/-! ### Exponential Perron asymptotics along Fibonacci cutoffs -/

private lemma exists_pos_bounds_extend_prefix_nat {f g : ℕ → ℝ} {m₀ : ℕ}
    (hf : ∀ m, 0 < f m) (hg : ∀ m, 0 < g m)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (htail : ∀ m, m₀ ≤ m → c₁ * g m ≤ f m ∧ f m ≤ c₂ * g m) :
    ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∀ m : ℕ, d₁ * g m ≤ f m ∧ f m ≤ d₂ * g m := by
  induction m₀ generalizing c₁ c₂ with
  | zero => exact ⟨c₁, hc₁, c₂, hc₂, fun m ↦ htail m (Nat.zero_le m)⟩
  | succ n ih =>
    refine ih (c₁ := min c₁ (f n / g n)) (c₂ := max c₂ (f n / g n))
      (lt_min hc₁ (_root_.div_pos (hf n) (hg n))) (lt_of_lt_of_le hc₂ (le_max_left _ _)) ?_
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hg n).le)
          (div_mul_cancel₀ _ (hg n).ne').le,
        le_trans (div_mul_cancel₀ _ (hg n).ne').symm.le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hg n).le)⟩
    · have hm' := htail m (by omega)
      exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hg m).le) hm'.1,
        le_trans hm'.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg m).le)⟩

/-- Along Fibonacci cutoffs $F_{m+2} - 1$, $M_k(F_{m+2} - 1) \asymp_k e_k^m$ uniformly for all
$k, m \in \mathbb{N}$. -/
theorem fibPartitionMoment_fib_sub_one_asymp (k : ℕ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ m : ℕ,
      c₁ * fibPartitionMomentGrowth k ^ m ≤ (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) ∧
        (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) ≤ c₂ * fibPartitionMomentGrowth k ^ m := by
  set T := fibPartitionMomentMatrix k
  set top : FibMomentState k := Sum.inl ⟨k, Nat.lt_succ_self k⟩
  set v0 := fibPartitionMomentVec k 0
  obtain ⟨r, hr, hr_eq, v, w, _, _, _, _, _, _, _, _, _, _, _, _, hPpos, _, hlim⟩ :=
    (isPrimitive_fibPartitionMomentMatrix k).exists_perronProjection_exp_bound
  have hr_e : r = fibPartitionMomentGrowth k := hr_eq
  set P := vecMulVec v w
  set L : ℝ := ∑ j : FibMomentState k, P top j * v0 j
  have hL_pos : 0 < L := by
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hPpos top j).le
      (fibPartitionMomentVec_nonneg k 0 j)) ⟨top, Finset.mem_univ top, ?_⟩
    have hv0_top : v0 top = 1 := fibPartitionMomentVec_zero_top k
    rw [hv0_top, mul_one]
    exact hPpos top top
  have hlim_ratio : Tendsto (fun m : ℕ ↦ (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) / r ^ m)
      atTop (𝓝 L) := by
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ j : FibMomentState k, ((r⁻¹ • T) ^ m) top j * v0 j)
        atTop (𝓝 L) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      have hcoord : Tendsto (fun m : ℕ ↦ ((r⁻¹ • T) ^ m) top j) atTop (𝓝 (P top j)) :=
        ((continuous_apply_apply top j).tendsto P).comp hlim
      exact hcoord.mul_const (v0 j)
    refine hsum_lim.congr fun m ↦ ?_
    have hpow_smul : ((r⁻¹ • T) ^ m) = (r ^ m)⁻¹ • (T ^ m) := by
      rw [smul_pow, inv_pow]
    have hvec_top : (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) = ((T ^ m) *ᵥ v0) top := by
      rw [fibPartitionMomentMatrix_pow_mulVec_fibPartitionMomentVec,
        fibPartitionMomentVec_top_eq_fibPartitionMoment]
    rw [hvec_top, hpow_smul, Matrix.mulVec, dotProduct]
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [div_eq_inv_mul]
  have hIoo : ∀ᶠ m in atTop,
      (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) / r ^ m ∈ Set.Ioo (L / 2) (2 * L) :=
    hlim_ratio.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_atTop] at hIoo
  obtain ⟨m₀, hm₀⟩ := hIoo
  have htail : ∀ m, m₀ ≤ m → (L / 2) * r ^ m ≤ (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) ∧
      (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) ≤ (2 * L) * r ^ m := by
    intro m hm
    obtain ⟨h1, h2⟩ := hm₀ m hm
    have hrpow : 0 < r ^ m := pow_pos hr m
    exact ⟨(le_div_iff₀ hrpow).mp h1.le, (div_le_iff₀ hrpow).mp h2.le⟩
  rw [hr_e] at hr htail
  exact exists_pos_bounds_extend_prefix_nat
    (fun m ↦ by exact_mod_cast fibPartitionMoment_pos k (fib (m + 2) - 1))
    (fun m ↦ pow_pos hr m) (half_pos hL_pos) (by positivity) htail

/-! ### Stockmeyer bounds on $e_k$, Sanna's limit, and $M_k(H)$ asymptotics -/

private lemma fib_sq_sub_one_lt_fib_two_mul_sub_one {j : ℕ} (hj : 2 ≤ j) :
    fib j ^ 2 - 1 < fib (2 * j - 1) := by
  have h1 : 1 ≤ fib (j - 1) ^ 2 := Nat.one_le_pow 2 _ (fib_pos.mpr (by omega))
  have hadd := fib_two_mul_add_one (n := j - 1)
  rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega, show j - 1 + 1 = j by omega] at hadd
  omega

/-- Lower Stockmeyer bound $\varphi^{k/2} \le e_k$ for all $k \in \mathbb{N}$. -/
theorem goldenRatio_pow_div_two_le_fibPartitionMomentGrowth (k : ℕ) :
    Real.goldenRatio ^ ((k : ℝ) / 2) ≤ fibPartitionMomentGrowth k := by
  set e := fibPartitionMomentGrowth k
  set b := Real.goldenRatio ^ ((k : ℝ) / 2)
  have he_pos : 0 < e :=
    perronRoot_pos_of_isIrreducible (isIrreducible_fibPartitionMomentMatrix k)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos Real.goldenRatio_pos _
  obtain ⟨_, _, c₂, hc₂, hbound⟩ := fibPartitionMoment_fib_sub_one_asymp k
  by_contra hlt
  have heb : e < b := lt_of_not_ge hlt
  have hratio_lim : Tendsto (fun m : ℕ ↦ (e / b) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he_pos.le hb_pos.le)
      ((div_lt_one hb_pos).mpr heb)
  have hsub_lim : Tendsto (fun j : ℕ ↦ (e / b) ^ (2 * j - 3)) atTop (𝓝 0) :=
    hratio_lim.comp (tendsto_atTop_mono (fun j ↦ Nat.le_refl _) (by
      rw [tendsto_atTop_atTop]
      intro N
      exact ⟨N + 2, fun j hj ↦ by omega⟩))
  set c₀ := Real.goldenRatio ^ (-(k : ℝ) / 2) / c₂
  have hc₀ : 0 < c₀ := _root_.div_pos (Real.rpow_pos_of_pos Real.goldenRatio_pos _) hc₂
  obtain ⟨j, hj2, hj_small⟩ := ((eventually_ge_atTop 2).and
    (hsub_lim.eventually (gt_mem_nhds hc₀))).exists
  set m := 2 * j - 3
  have hm_eq : m + 2 = 2 * j - 1 := by omega
  have hmem : fib j ^ 2 - 1 ∈ Finset.range (fib (m + 2)) := by
    rw [Finset.mem_range, hm_eq]
    exact fib_sq_sub_one_lt_fib_two_mul_sub_one hj2
  have hlow_nat : fib j ^ k ≤ fibPartitionMoment k (fib (m + 2) - 1) := by
    have hpos : 1 ≤ fib (m + 2) := fib_pos.mpr (by omega)
    rw [fibPartitionMoment_def, show fib (m + 2) - 1 + 1 = fib (m + 2) by omega]
    calc
      fib j ^ k = fibPartition (fib j ^ 2 - 1) ^ k := by rw [fibPartition_fib_sq_sub_one hj2]
      _ ≤ ∑ n ∈ Finset.range (fib (m + 2)), fibPartition n ^ k :=
        Finset.single_le_sum (f := fun n ↦ fibPartition n ^ k) (fun _ _ ↦ Nat.zero_le _) hmem
  have hlow_phi : Real.goldenRatio ^ (k * (j - 2)) ≤ (fib j : ℝ) ^ k := by
    have h1 := goldenRatio_pow_sub_two_le_fib hj2
    have h2 : (Real.goldenRatio ^ (j - 2)) ^ k ≤ (fib j : ℝ) ^ k :=
      pow_le_pow_left₀ (pow_nonneg Real.goldenRatio_pos.le _) h1 k
    rwa [← pow_mul, mul_comm] at h2
  have hphi_eq :
      (Real.goldenRatio ^ (k * (j - 2)) : ℝ) = Real.goldenRatio ^ (-(k : ℝ) / 2) * b ^ m := by
    have hk_eq : ((k * (j - 2) : ℕ) : ℝ) = -(k : ℝ) / 2 + ((k : ℝ) / 2) * (m : ℝ) := by
      have hm_r : (m : ℝ) = 2 * (j : ℝ) - 3 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hj_r : ((j - 2 : ℕ) : ℝ) = (j : ℝ) - 2 := by
        rw [Nat.cast_sub hj2]
        push_cast
        ring
      rw [Nat.cast_mul, hj_r, hm_r]
      ring
    rw [← Real.rpow_natCast Real.goldenRatio (k * (j - 2)), hk_eq,
      Real.rpow_add Real.goldenRatio_pos]
    congr 1
    rw [Real.rpow_mul Real.goldenRatio_pos.le, Real.rpow_natCast]
  have hchain : Real.goldenRatio ^ (-(k : ℝ) / 2) * b ^ m ≤ c₂ * e ^ m := by
    have hlow_real : (fib j : ℝ) ^ k ≤ (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) := by
      exact_mod_cast hlow_nat
    exact (hphi_eq ▸ hlow_real.trans' hlow_phi).trans (hbound m).2
  have hb_m : 0 < b ^ m := pow_pos hb_pos m
  have hratio_ge : c₀ ≤ (e / b) ^ m := by
    dsimp only [c₀]
    rw [div_pow, le_div_iff₀ hb_m, div_mul_eq_mul_div, div_le_iff₀ hc₂]
    linarith
  exact absurd hj_small (not_lt_of_ge hratio_ge)

/-- Upper Stockmeyer bound $e_k \le \varphi^{1 + k/2}$ for all $k \in \mathbb{N}$. -/
theorem fibPartitionMomentGrowth_le_goldenRatio (k : ℕ) :
    fibPartitionMomentGrowth k ≤ Real.goldenRatio ^ (1 + (k : ℝ) / 2) := by
  set e := fibPartitionMomentGrowth k
  set B := Real.goldenRatio ^ (1 + (k : ℝ) / 2)
  have he_pos : 0 < e :=
    perronRoot_pos_of_isIrreducible (isIrreducible_fibPartitionMomentMatrix k)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos Real.goldenRatio_pos _
  obtain ⟨c₁, hc₁, _, _, hbound⟩ := fibPartitionMoment_fib_sub_one_asymp k
  by_contra hlt
  have hBe : B < e := lt_of_not_ge hlt
  have hratio_lim : Tendsto (fun m : ℕ ↦ (B / e) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB_pos.le he_pos.le)
      ((div_lt_one he_pos).mpr hBe)
  set c₀ := c₁ / B
  have hc₀ : 0 < c₀ := _root_.div_pos hc₁ hB_pos
  obtain ⟨m, hm_small⟩ := (hratio_lim.eventually (gt_mem_nhds hc₀)).exists
  have hF_pos : (0 : ℝ) < (fib (m + 2) : ℝ) := by exact_mod_cast fib_pos.mpr (by omega)
  have hup_sum : (fibPartitionMoment k (fib (m + 2) - 1) : ℝ) ≤
      (fib (m + 2) : ℝ) ^ (1 + (k : ℝ) / 2) := by
    have hpos : 1 ≤ fib (m + 2) := fib_pos.mpr (by omega)
    rw [fibPartitionMoment_def, show fib (m + 2) - 1 + 1 = fib (m + 2) by omega, Nat.cast_sum]
    calc
      ∑ n ∈ Finset.range (fib (m + 2)), ((fibPartition n ^ k : ℕ) : ℝ)
          ≤ ∑ _n ∈ Finset.range (fib (m + 2)), (fib (m + 2) : ℝ) ^ ((k : ℝ) / 2) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn_lt : n < fib (m + 2) := Finset.mem_range.mp hn
            have hn1 : (n : ℝ) + 1 ≤ (fib (m + 2) : ℝ) := by exact_mod_cast hn_lt
            have hsqrt : (fibPartition n : ℝ) ≤ Real.sqrt (fib (m + 2) : ℝ) :=
              (fibPartition_le_sqrt n).trans (Real.sqrt_le_sqrt hn1)
            calc
              ((fibPartition n ^ k : ℕ) : ℝ) = (fibPartition n : ℝ) ^ k := by push_cast; rfl
              _ ≤ (Real.sqrt (fib (m + 2) : ℝ)) ^ k :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hsqrt k
              _ = ((fib (m + 2) : ℝ) ^ (1 / 2 : ℝ)) ^ (k : ℝ) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
              _ = (fib (m + 2) : ℝ) ^ ((k : ℝ) / 2) := by
                rw [← Real.rpow_mul hF_pos.le]
                congr 1
                ring
      _ = (fib (m + 2) : ℝ) * (fib (m + 2) : ℝ) ^ ((k : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (fib (m + 2) : ℝ) ^ (1 : ℝ) * (fib (m + 2) : ℝ) ^ ((k : ℝ) / 2) := by
            rw [Real.rpow_one]
      _ = (fib (m + 2) : ℝ) ^ (1 + (k : ℝ) / 2) :=
            (Real.rpow_add hF_pos 1 ((k : ℝ) / 2)).symm
  have hF_le : (fib (m + 2) : ℝ) ≤ Real.goldenRatio ^ (m + 1) := by
    simpa using fib_le_goldenRatio_pow_sub_one (n := m + 2) (by omega)
  have hup_phi : (fib (m + 2) : ℝ) ^ (1 + (k : ℝ) / 2) ≤ B * B ^ m := by
    have h1 : (fib (m + 2) : ℝ) ^ (1 + (k : ℝ) / 2) ≤
        (Real.goldenRatio ^ (m + 1)) ^ (1 + (k : ℝ) / 2) :=
      Real.rpow_le_rpow hF_pos.le hF_le (by positivity)
    refine h1.trans_eq ?_
    calc
      (Real.goldenRatio ^ (m + 1)) ^ (1 + (k : ℝ) / 2)
          = (Real.goldenRatio ^ ((m + 1 : ℕ) : ℝ)) ^ (1 + (k : ℝ) / 2) := by
            rw [Real.rpow_natCast]
      _ = Real.goldenRatio ^ ((1 + (k : ℝ) / 2) + (1 + (k : ℝ) / 2) * (m : ℝ)) := by
            rw [← Real.rpow_mul Real.goldenRatio_pos.le]
            congr 1
            push_cast
            ring
      _ = B * Real.goldenRatio ^ ((1 + (k : ℝ) / 2) * (m : ℝ)) := by
            rw [Real.rpow_add Real.goldenRatio_pos]
      _ = B * B ^ m := by
            congr 1
            dsimp only [B]
            rw [Real.rpow_mul Real.goldenRatio_pos.le, Real.rpow_natCast]
  have hchain : c₁ * e ^ m ≤ B * B ^ m := (hbound m).1.trans (hup_sum.trans hup_phi)
  have he_m : 0 < e ^ m := pow_pos he_pos m
  have hratio_ge : c₀ ≤ (B / e) ^ m := by
    dsimp only [c₀]
    rw [div_pow, le_div_iff₀ he_m, div_mul_eq_mul_div, div_le_iff₀ hB_pos]
    linarith
  exact absurd hm_small (not_lt_of_ge hratio_ge)

/-- For every $k \in \mathbb{N}$, the moment growth base $e_k$ is strictly positive. -/
theorem fibPartitionMomentGrowth_pos (k : ℕ) : 0 < fibPartitionMomentGrowth k :=
  perronRoot_pos_of_isIrreducible (isIrreducible_fibPartitionMomentMatrix k)

/-- For every integer $k \ge 1$, the moment growth base satisfies $1 < e_k$. -/
theorem one_lt_fibPartitionMomentGrowth {k : ℕ} (hk : 1 ≤ k) :
    1 < fibPartitionMomentGrowth k := by
  have hk2 : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  have h1 : (1 : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2) :=
    Real.one_lt_rpow Real.one_lt_goldenRatio hk2
  exact lt_of_lt_of_le h1 (goldenRatio_pow_div_two_le_fibPartitionMomentGrowth k)

/-- Sanna's spectral limit: $e_k^{1/k} \to \sqrt{\varphi}$ as $k \to \infty$. -/
theorem tendsto_fibPartitionMomentGrowth_rpow_inv :
    Tendsto (fun k : ℕ ↦ fibPartitionMomentGrowth k ^ (k : ℝ)⁻¹) atTop
      (𝓝 (Real.sqrt Real.goldenRatio)) := by
  have hup_lim : Tendsto (fun k : ℕ ↦ Real.goldenRatio ^ ((k : ℝ)⁻¹ + 1 / 2)) atTop
      (𝓝 (Real.sqrt Real.goldenRatio)) := by
    have hexp : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ + 1 / 2) atTop (𝓝 (0 + 1 / 2)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.add tendsto_const_nhds
    have hpow := (continuousAt_const_rpow (a := Real.goldenRatio) Real.goldenRatio_pos.ne').tendsto
      |>.comp hexp
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_inv : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
    calc
      Real.sqrt Real.goldenRatio = (Real.goldenRatio ^ ((k : ℝ) / 2)) ^ (k : ℝ)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.goldenRatio_pos.le]
        congr 1
        field_simp
      _ ≤ fibPartitionMomentGrowth k ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg Real.goldenRatio_pos.le _)
          (goldenRatio_pow_div_two_le_fibPartitionMomentGrowth k) hk_inv
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_inv : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
    have he_pos : 0 < fibPartitionMomentGrowth k :=
      lt_trans zero_lt_one (one_lt_fibPartitionMomentGrowth hk)
    calc
      fibPartitionMomentGrowth k ^ (k : ℝ)⁻¹
          ≤ (Real.goldenRatio ^ (1 + (k : ℝ) / 2)) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow he_pos.le (fibPartitionMomentGrowth_le_goldenRatio k) hk_inv
      _ = Real.goldenRatio ^ ((k : ℝ)⁻¹ + 1 / 2) := by
        rw [← Real.rpow_mul Real.goldenRatio_pos.le]
        congr 1
        field_simp

/-- Sanna's theorem (uniform two-sided form): for every integer $k \ge 1$, there exist constants
$c_1, c_2 > 0$ depending only on $k$ such that for all integers $H \ge 1$,
$$c_1 H^{\log e_k / \log \varphi} \le M_k(H) \le c_2 H^{\log e_k / \log \varphi}.$$ -/
theorem fibPartitionMoment_asymp_rpow {k : ℕ} (hk : 1 ≤ k) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ H : ℕ, 1 ≤ H →
      c₁ * (H : ℝ) ^ (Real.log (fibPartitionMomentGrowth k) / Real.log Real.goldenRatio) ≤
        (fibPartitionMoment k H : ℝ) ∧
      (fibPartitionMoment k H : ℝ) ≤
        c₂ * (H : ℝ) ^ (Real.log (fibPartitionMomentGrowth k) / Real.log Real.goldenRatio) := by
  set e := fibPartitionMomentGrowth k
  set s := Real.log e / Real.log Real.goldenRatio
  have he1 : 1 < e := one_lt_fibPartitionMomentGrowth hk
  have he_pos : 0 < e := lt_trans zero_lt_one he1
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hs_pos : 0 < s := _root_.div_pos (Real.log_pos he1) hlogφ
  have hphi_s : Real.goldenRatio ^ s = e := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos,
      show Real.log Real.goldenRatio * s = Real.log e by
        dsimp only [s]; field_simp,
      Real.exp_log he_pos]
  have hpow_phi_s (n : ℕ) : (Real.goldenRatio ^ n) ^ s = e ^ n := by
    rw [← Real.rpow_natCast Real.goldenRatio n, ← Real.rpow_mul Real.goldenRatio_pos.le,
      mul_comm, Real.rpow_mul Real.goldenRatio_pos.le, hphi_s, Real.rpow_natCast]
  obtain ⟨c₁, hc₁, c₂, hc₂, hfib⟩ := fibPartitionMoment_fib_sub_one_asymp k
  refine ⟨c₁ / e ^ 2, _root_.div_pos hc₁ (pow_pos he_pos 2), c₂ * e, mul_pos hc₂ he_pos,
    fun H hH ↦ ?_⟩
  set M := greatestFib H
  have hM2 : 2 ≤ M := le_greatestFib.mpr (by rw [fib_two]; exact hH)
  have hFM_le : fib M ≤ H := fib_greatestFib_le H
  have hH_lt : H < fib (M + 1) := lt_fib_greatestFib_add_one H
  have hFM_pos : 1 ≤ fib M := fib_pos.mpr (by omega)
  have hFM1_pos : 1 ≤ fib (M + 1) := fib_pos.mpr (by omega)
  constructor
  · have hmono : fibPartitionMoment k (fib M - 1) ≤ fibPartitionMoment k H :=
      fibPartitionMoment_mono k (by omega)
    have hlow1 : c₁ * e ^ (M - 2) ≤ (fibPartitionMoment k H : ℝ) := by
      have hm_eq : M - 2 + 2 = M := by omega
      have hfib_low := (hfib (M - 2)).1
      rw [hm_eq] at hfib_low
      have hmono_r : (fibPartitionMoment k (fib M - 1) : ℝ) ≤ (fibPartitionMoment k H : ℝ) := by
        exact_mod_cast hmono
      exact hfib_low.trans hmono_r
    have hH_le_phi : (H : ℝ) ≤ Real.goldenRatio ^ M := by
      have h1 : (H : ℝ) ≤ (fib (M + 1) : ℝ) := by exact_mod_cast hH_lt.le
      have h2 : (fib (M + 1) : ℝ) ≤ Real.goldenRatio ^ M := by
        simpa using fib_le_goldenRatio_pow_sub_one (n := M + 1) (by omega)
      exact h1.trans h2
    have hpow_le : (H : ℝ) ^ s ≤ e ^ 2 * e ^ (M - 2) := by
      calc
        (H : ℝ) ^ s ≤ (Real.goldenRatio ^ M) ^ s :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le_phi hs_pos.le
        _ = e ^ M := hpow_phi_s M
        _ = e ^ 2 * e ^ (M - 2) := by
          rw [← pow_add]
          congr 1
          omega
    calc
      (c₁ / e ^ 2) * (H : ℝ) ^ s ≤ (c₁ / e ^ 2) * (e ^ 2 * e ^ (M - 2)) :=
        mul_le_mul_of_nonneg_left hpow_le (div_nonneg hc₁.le (pow_nonneg he_pos.le 2))
      _ = c₁ * e ^ (M - 2) := by field_simp
      _ ≤ (fibPartitionMoment k H : ℝ) := hlow1
  · have hmono : fibPartitionMoment k H ≤ fibPartitionMoment k (fib (M + 1) - 1) :=
      fibPartitionMoment_mono k (by omega)
    have hup1 : (fibPartitionMoment k H : ℝ) ≤ c₂ * e ^ (M - 1) := by
      have hm_eq : M - 1 + 2 = M + 1 := by omega
      have hfib_up := (hfib (M - 1)).2
      rw [hm_eq] at hfib_up
      have hmono_r :
          (fibPartitionMoment k H : ℝ) ≤ (fibPartitionMoment k (fib (M + 1) - 1) : ℝ) := by
        exact_mod_cast hmono
      exact hmono_r.trans hfib_up
    have hphi_le : Real.goldenRatio ^ (M - 2) ≤ (H : ℝ) :=
      (goldenRatio_pow_sub_two_le_fib hM2).trans (by exact_mod_cast hFM_le)
    have hpow_ge : e ^ (M - 2) ≤ (H : ℝ) ^ s := by
      calc
        e ^ (M - 2) = (Real.goldenRatio ^ (M - 2)) ^ s := (hpow_phi_s (M - 2)).symm
        _ ≤ (H : ℝ) ^ s := Real.rpow_le_rpow (pow_nonneg Real.goldenRatio_pos.le _)
            hphi_le hs_pos.le
    calc
      (fibPartitionMoment k H : ℝ) ≤ c₂ * e ^ (M - 1) := hup1
      _ = (c₂ * e) * e ^ (M - 2) := by
        have hm_eq : M - 1 = (M - 2) + 1 := by omega
        rw [hm_eq, pow_succ]
        ring
      _ ≤ (c₂ * e) * (H : ℝ) ^ s := mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hc₂.le he_pos.le)

/-- Sanna's theorem (`Asymptotics.IsTheta` form): for every integer $k \ge 1$,
$M_k(H) = \Theta_k(H^{\log e_k / \log \varphi})$ as $H \to \infty$. -/
theorem fibPartitionMoment_isTheta_rpow {k : ℕ} (hk : 1 ≤ k) :
    (fun H : ℕ ↦ (fibPartitionMoment k H : ℝ)) =Θ[atTop]
      fun H : ℕ ↦
        (H : ℝ) ^ (Real.log (fibPartitionMomentGrowth k) / Real.log Real.goldenRatio) := by
  obtain ⟨c₁, hc₁, c₂, _, hbound⟩ := fibPartitionMoment_asymp_rpow hk
  set s := Real.log (fibPartitionMomentGrowth k) / Real.log Real.goldenRatio
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound c₂ ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hM : 0 ≤ (fibPartitionMoment k H : ℝ) := Nat.cast_nonneg _
    have hHpow : 0 ≤ (H : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hM, Real.norm_of_nonneg hHpow]
    exact (hbound H hH).2
  · refine Asymptotics.IsBigO.of_bound c₁⁻¹ ?_
    filter_upwards [eventually_ge_atTop 1] with H hH
    have hM : 0 ≤ (fibPartitionMoment k H : ℝ) := Nat.cast_nonneg _
    have hHpow : 0 ≤ (H : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hM, Real.norm_of_nonneg hHpow]
    have hlow := (hbound H hH).1
    have hmul := mul_le_mul_of_nonneg_left hlow (inv_pos.mpr hc₁).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul

end PaperLib.Nat
