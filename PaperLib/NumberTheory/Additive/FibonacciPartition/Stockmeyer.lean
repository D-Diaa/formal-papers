module

public import PaperLib.NumberTheory.Additive.FibonacciPartition.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stockmeyer's Sharp Upper Bound for Fibonacci Partitions

This module proves Stockmeyer's theorem (2008) for the Fibonacci partition function $R(n)$:
$R(n) \le \sqrt{n + 1}$ for every $n \in \mathbb{N}$, with equality if and only if
$n = F_m^2 - 1$ for some integer $m \ge 2$.

We follow Stockmeyer's three-variable bounded-partition dynamic system
$(x_m(n), y_m(n), z_m(n))$ on $0 \le n < F_{m+1}$, where
$x_m(n) = R_{m+1}(n)$, $y_m(n) = R_{m+2}(F_{m+2} + n)$, and
$z_m(n) = R_{m+3}(F_{m+3} + n)$, establishing the exact one-step and two-step transitions, the
9-inequality quadratic invariant by induction on $m$, the explicit equality witness
$R(F_k^2 - 1) = F_k$ ($k \ge 2$), and the converse equality classification. The bounded-partition
transition lemmas are also exposed directly on `PaperLib.Nat.fibPartitionBelow` for downstream
moment transfer matrices.

## Main declarations

* `PaperLib.Nat.fibPartitionBelow_succ_lt`, `PaperLib.Nat.fibPartitionBelow_add_three_fib_add`,
  `PaperLib.Nat.fibPartitionBelow_add_two_fib_add_lt`,
  `PaperLib.Nat.fibPartitionBelow_add_three_fib_add_two`,
  `PaperLib.Nat.fibPartitionBelow_add_four_fib_add_two`: one-step and two-step transition
  identities for bounded-index Fibonacci partitions on $0 \le n < F_{m+1}$.
* `PaperLib.Nat.fib_two_mul_add_two_add_fib_sq`: Fibonacci identity $F_{2k+2} + F_k^2 = F_{k+2}^2$.
* `PaperLib.Nat.fibPartition_fib_sq_sub_one`: equality family $R(F_k^2 - 1) = F_k$ for all
  $k \ge 2$.
* `PaperLib.Nat.fibPartition_sq_le`, `PaperLib.Nat.fibPartition_sq_eq_iff`: integer-square forms
  $R(n)^2 \le n + 1$ and $R(n)^2 = n + 1 \iff \exists m \ge 2,\, n = F_m^2 - 1$.
* `PaperLib.Nat.fibPartition_le_sqrt`, `PaperLib.Nat.fibPartition_eq_sqrt_iff`: Stockmeyer's
  theorem over $\mathbb{R}$, $R(n) \le \sqrt{n + 1}$ with equality iff $n = F_m^2 - 1$ for some
  $m \ge 2$.

## References

* D. A. Klarner, *Partitions of $N$ into Distinct Fibonacci Numbers*, The Fibonacci Quarterly
  **6** (1968), no. 4, 235–244, `doi:10.1080/00150517.1968.12431215`.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  `doi:10.1002/9781118033067`.
* A. Knopfmacher, R. F. Tichy, S. Wagner, and V. Ziegler, *Graphs, partitions and Fibonacci
  numbers*, Discrete Applied Mathematics **155** (2007), no. 10, 1175–1187,
  `doi:10.1016/j.dam.2006.10.010`.
* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the Theory
  of Numbers*, 6th ed., Oxford University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Bounded-partition transitions -/

private lemma fibPartitionBelow_le_two_eq_zero {M n : ℕ} (hM : M ≤ 2) (hn : 0 < n) :
    fibPartitionBelow M n = 0 := by
  rw [fibPartitionBelow_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_fibPartitionsBelow_iff] at hS
  have hSempty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have := hS.1 k hk
    omega
  rw [hSempty, Finset.sum_empty] at hS
  omega

/-- One-step stabilization of `x_m(n)` for $0 \le n < F_{m+1}$:
$R_{m+2}(n) = R_{m+1}(n)$. -/
theorem fibPartitionBelow_succ_lt {m n : ℕ} (hn : n < fib (m + 1)) :
    fibPartitionBelow (m + 2) n = fibPartitionBelow (m + 1) n := by
  cases m with
  | zero =>
    have hf1 : fib (0 + 1) = 1 := by decide
    have hn0 : n = 0 := by omega
    subst hn0
    simp
  | succ m =>
    have hlt1 : n < fib (m + 2) := lt_of_lt_of_le hn le_rfl
    have hlt2 : n < fib (m + 3) :=
      lt_of_lt_of_le hn (fib_mono (by omega))
    rw [fibPartitionBelow_eq_fibPartition hlt1, fibPartitionBelow_eq_fibPartition hlt2]

/-- One-step transition of `z_{m+1}(n)` for $0 \le n < F_{m+1}$:
$R_{m+4}(F_{m+4} + n) = R_{m+1}(n) + R_{m+2}(F_{m+2} + n)$. -/
theorem fibPartitionBelow_add_three_fib_add {m n : ℕ} (hn : n < fib (m + 1)) :
    fibPartitionBelow (m + 4) (fib (m + 4) + n) =
      fibPartitionBelow (m + 1) n + fibPartitionBelow (m + 2) (fib (m + 2) + n) := by
  have hrec4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have hfib4 : 3 ≤ fib (m + 4) := by
    calc
      3 = fib 4 := by decide
      _ ≤ fib (m + 4) := fib_mono (by omega)
  rw [fibPartitionBelow_succ (M := m + 3) (n := fib (m + 4) + n) (by omega)]
  have hzero : fibPartitionBelow (m + 3) (fib (m + 4) + n) = 0 := by
    apply fibPartitionBelow_eq_zero_of_lt (M := m + 3) (by omega)
    change fib (m + 4) - 2 < fib (m + 4) + n
    omega
  have hle : fib (m + 3) ≤ fib (m + 4) + n := by omega
  have hsub : fib (m + 4) + n - fib (m + 3) = fib (m + 2) + n := by omega
  rw [hzero, zero_add, ite_eq_left hle, hsub]
  rw [fibPartitionBelow_succ (M := m + 2) (n := fib (m + 2) + n) (by omega)]
  rw [ite_eq_left (Nat.le_add_right _ _), add_tsub_cancel_left]
  rw [fibPartitionBelow_succ_lt hn, add_comm]

/-- Two-step transition of `x_{m+2}(F_{m+2} + n)` for $0 \le n < F_{m+1}$:
$R_{m+3}(F_{m+2} + n) = R_{m+1}(n) + R_{m+2}(F_{m+2} + n)$. -/
theorem fibPartitionBelow_add_two_fib_add_lt {m n : ℕ} (hn : n < fib (m + 1)) :
    fibPartitionBelow (m + 3) (fib (m + 2) + n) =
      fibPartitionBelow (m + 1) n + fibPartitionBelow (m + 2) (fib (m + 2) + n) := by
  rw [fibPartitionBelow_succ (M := m + 2) (n := fib (m + 2) + n) (by omega)]
  rw [ite_eq_left (Nat.le_add_right _ _), add_tsub_cancel_left]
  rw [fibPartitionBelow_succ_lt hn, add_comm]

/-- Two-step transition of `y_{m+2}(F_{m+2} + n)` for $0 \le n < F_{m+1}$:
$R_{m+4}(F_{m+4} + (F_{m+2} + n)) = R_{m+2}(F_{m+2} + n)$. -/
theorem fibPartitionBelow_add_three_fib_add_two {m n : ℕ} (hn : n < fib (m + 1)) :
    fibPartitionBelow (m + 4) (fib (m + 4) + (fib (m + 2) + n)) =
      fibPartitionBelow (m + 2) (fib (m + 2) + n) := by
  have hrec4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have hrec3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  have hfib4 : 3 ≤ fib (m + 4) := by
    calc
      3 = fib 4 := by decide
      _ ≤ fib (m + 4) := fib_mono (by omega)
  have hfib3 : 2 ≤ fib (m + 3) := by
    calc
      2 = fib 3 := by decide
      _ ≤ fib (m + 3) := fib_mono (by omega)
  have hfib1_le : fib (m + 1) ≤ fib (m + 2) := fib_le_fib_succ
  rw [fibPartitionBelow_succ (M := m + 3) (by omega)]
  have hzero1 : fibPartitionBelow (m + 3) (fib (m + 4) + (fib (m + 2) + n)) = 0 := by
    apply fibPartitionBelow_eq_zero_of_lt (M := m + 3) (by omega)
    change fib (m + 4) - 2 < fib (m + 4) + (fib (m + 2) + n)
    omega
  have hle1 : fib (m + 3) ≤ fib (m + 4) + (fib (m + 2) + n) := by omega
  have hsub1 : fib (m + 4) + (fib (m + 2) + n) - fib (m + 3) =
      fib (m + 2) + (fib (m + 2) + n) := by omega
  rw [hzero1, zero_add, ite_eq_left hle1, hsub1]
  rw [fibPartitionBelow_succ (M := m + 2) (by omega)]
  have hzero2 : fibPartitionBelow (m + 2) (fib (m + 2) + (fib (m + 2) + n)) = 0 := by
    apply fibPartitionBelow_eq_zero_of_lt (M := m + 2) (by omega)
    change fib (m + 3) - 2 < fib (m + 2) + (fib (m + 2) + n)
    omega
  have hle2 : fib (m + 2) ≤ fib (m + 2) + (fib (m + 2) + n) := by omega
  have hsub2 : fib (m + 2) + (fib (m + 2) + n) - fib (m + 2) = fib (m + 2) + n := by omega
  rw [hzero2, zero_add, ite_eq_left hle2, hsub2]

/-- Two-step transition of `z_{m+2}(F_{m+2} + n)` for $0 \le n < F_{m+1}$:
$R_{m+5}(F_{m+5} + (F_{m+2} + n)) = R_{m+1}(n) + R_{m+2}(F_{m+2} + n)$. -/
theorem fibPartitionBelow_add_four_fib_add_two {m n : ℕ} (hn : n < fib (m + 1)) :
    fibPartitionBelow (m + 5) (fib (m + 5) + (fib (m + 2) + n)) =
      fibPartitionBelow (m + 1) n + fibPartitionBelow (m + 2) (fib (m + 2) + n) := by
  have hrec5 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib_add_two
  have hrec4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have hfib5 : 5 ≤ fib (m + 5) := by
    calc
      5 = fib 5 := by decide
      _ ≤ fib (m + 5) := fib_mono (by omega)
  rw [fibPartitionBelow_succ (M := m + 4) (by omega)]
  have hzero : fibPartitionBelow (m + 4) (fib (m + 5) + (fib (m + 2) + n)) = 0 := by
    apply fibPartitionBelow_eq_zero_of_lt (M := m + 4) (by omega)
    change fib (m + 5) - 2 < fib (m + 5) + (fib (m + 2) + n)
    omega
  have hle : fib (m + 4) ≤ fib (m + 5) + (fib (m + 2) + n) := by omega
  have hsub : fib (m + 5) + (fib (m + 2) + n) - fib (m + 4) = fib (m + 4) + n := by omega
  rw [hzero, zero_add, ite_eq_left hle, hsub]
  exact fibPartitionBelow_add_three_fib_add hn

/-! ### Stockmeyer's 9-inequality quadratic invariant -/

private def StockInv (m n x y z : ℕ) : Prop :=
  x ^ 2 ≤ n + 1 ∧
  2 * x * y + y ^ 2 ≤ fib (m + 2) ∧
  2 * x * z + z ^ 2 ≤ fib (m + 3) ∧
  x ^ 2 + 2 * x * y ≤ fib (m + 2) ∧
  x ^ 2 + 2 * x * z ≤ fib (m + 3) ∧
  2 * x ^ 2 + 2 * x * y + y ^ 2 ≤ fib (m + 3) ∧
  2 * x ^ 2 + 2 * x * z + z ^ 2 ≤ fib (m + 4) ∧
  x ^ 2 + y ^ 2 ≤ fib (m + 1) ∧
  x ^ 2 + z ^ 2 ≤ fib (m + 2)

private lemma stockInv_step_one {m n x y z : ℕ} (h : StockInv m n x y z) :
    StockInv (m + 1) n x z (x + y) := by
  rcases h with ⟨hA, _, hB2, hC1, hC2, hD1, hD2, _, hE2⟩
  have _hf3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  have hf4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have hf5 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib_add_two
  refine ⟨hA, hB2, ?_, hC2, ?_, hD2, ?_, hE2, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

private lemma stockInv_step_two {m n x y z : ℕ} (h : StockInv m n x y z) :
    StockInv (m + 2) (fib (m + 2) + n) (x + y) y (x + y) := by
  rcases h with ⟨hA, hB1, _, _, _, hD1, _, hE1, _⟩
  have hf3 : fib (m + 3) = fib (m + 1) + fib (m + 2) := fib_add_two
  have hf4 : fib (m + 4) = fib (m + 2) + fib (m + 3) := fib_add_two
  have hf5 : fib (m + 5) = fib (m + 3) + fib (m + 4) := fib_add_two
  have hf6 : fib (m + 6) = fib (m + 4) + fib (m + 5) := fib_add_two
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma stockInv_fibPartitionBelow (m n : ℕ) (hn : n < fib (m + 1)) :
    StockInv m n (fibPartitionBelow (m + 1) n)
      (fibPartitionBelow (m + 2) (fib (m + 2) + n))
      (fibPartitionBelow (m + 3) (fib (m + 3) + n)) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    match m with
    | 0 =>
      have hf1 : fib (0 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      subst hn0
      have hx : fibPartitionBelow 1 0 = 1 := by simp
      have hy : fibPartitionBelow 2 (fib 2 + 0) = 0 := by
        rw [add_zero, show fib 2 = 1 by decide]
        exact fibPartitionBelow_le_two_eq_zero (by omega) zero_lt_one
      have hz : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
        rw [add_zero, show fib 3 = 2 by decide]
        exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
      change StockInv 0 0 (fibPartitionBelow 1 0) (fibPartitionBelow 2 (fib 2 + 0))
        (fibPartitionBelow 3 (fib 3 + 0))
      rw [hx, hy, hz]
      dsimp [StockInv]
      decide
    | 1 =>
      have hf2 : fib (1 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      subst hn0
      have h0 : StockInv 0 0 (fibPartitionBelow 1 0)
          (fibPartitionBelow 2 (fib 2 + 0)) (fibPartitionBelow 3 (fib 3 + 0)) :=
        ih 0 (by omega) 0 (by decide)
      have hs := stockInv_step_one h0
      have hf1 : (0 : ℕ) < fib 1 := by decide
      rwa [fibPartitionBelow_succ_lt hf1, fibPartitionBelow_add_three_fib_add hf1]
    | m' + 2 =>
      rcases lt_or_ge n (fib (m' + 2)) with hlt | hge
      · have hprev := ih (m' + 1) (by omega) n hlt
        have hs := stockInv_step_one hprev
        rw [fibPartitionBelow_succ_lt hlt, fibPartitionBelow_add_three_fib_add hlt]
        exact hs
      · let r := n - fib (m' + 2)
        have hrec3 : fib (m' + 2 + 1) = fib (m' + 1) + fib (m' + 2) := fib_add_two
        have hr_lt : r < fib (m' + 1) := by omega
        have hn_eq : fib (m' + 2) + r = n := by omega
        have hprev := ih m' (by omega) r hr_lt
        have hs := stockInv_step_two hprev
        rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt,
          fibPartitionBelow_add_three_fib_add_two hr_lt,
          fibPartitionBelow_add_four_fib_add_two hr_lt]
        exact hs

/-- Upper bound in Stockmeyer's theorem (integer-square form): $R(n)^2 \le n + 1$ for every
$n \in \mathbb{N}$. -/
theorem fibPartition_sq_le (n : ℕ) : fibPartition n ^ 2 ≤ n + 1 := by
  have hn_lt : n < fib (n + 2) := by
    have hle : n + 2 ≤ fib (n + 2) + 1 := le_fib_add_one (n + 2)
    omega
  have hinv := stockInv_fibPartitionBelow (n + 1) n hn_lt
  rw [← fibPartitionBelow_eq_fibPartition hn_lt]
  exact hinv.1

/-- Stockmeyer's real-valued upper bound: $R(n) \le \sqrt{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem fibPartition_le_sqrt (n : ℕ) :
    (fibPartition n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) := by
  refine Real.le_sqrt_of_sq_le ?_
  exact_mod_cast fibPartition_sq_le n

/-! ### Exact equality family $R(F_k^2 - 1) = F_k$ -/

/-- Exact Fibonacci identity $F_{2k+2} + F_k^2 = F_{k+2}^2$ for all $k \in \mathbb{N}$. -/
theorem fib_two_mul_add_two_add_fib_sq (k : ℕ) :
    fib (2 * k + 2) + fib k ^ 2 = fib (k + 2) ^ 2 := by
  have hadd := fib_add k (k + 1)
  have hidx : k + (k + 1) + 1 = 2 * k + 2 := by omega
  have hrec : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
  rw [hidx] at hadd
  zify [hadd, hrec] at *
  nlinarith

private lemma fib_sq_sub_one_lt_fib (k : ℕ) (hk : 2 ≤ k) :
    fib k ^ 2 - 1 < fib (2 * k - 1) := by
  have h1 : 1 ≤ fib (k - 1) := fib_pos.mpr (by omega)
  have h1sq : 1 ≤ fib (k - 1) ^ 2 := by nlinarith
  have _hpos : 1 ≤ fib k := fib_pos.mpr (by omega)
  have hadd := fib_two_mul_add_one (n := k - 1)
  have hidx1 : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
  have hidx2 : k - 1 + 1 = k := by omega
  rw [hidx1, hidx2] at hadd
  omega

private lemma fibPartitionBelow_4_fib_4 :
    fibPartitionBelow 4 (fib 4 + 0) = 1 := by
  have hy0 : fibPartitionBelow 2 (fib 2 + 0) = 0 := by
    rw [add_zero, show fib 2 = 1 by decide]
    exact fibPartitionBelow_le_two_eq_zero (by omega) zero_lt_one
  have hs := fibPartitionBelow_add_three_fib_add (m := 0) (n := 0) (by decide)
  rw [show fibPartitionBelow 1 0 = 1 by simp, hy0] at hs
  simpa using hs

private lemma fibPartitionBelow_5_fib_5 :
    fibPartitionBelow 5 (fib 5 + 0) = 1 := by
  have hz0 : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
    rw [add_zero, show fib 3 = 2 by decide]
    exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
  have hs := fibPartitionBelow_add_three_fib_add (m := 1) (n := 0) (by decide)
  rw [show fibPartitionBelow 2 0 = 1 by simp, hz0] at hs
  simpa using hs

private lemma fibPartitionBelow_fib_sq_triple {k : ℕ} (hk : 2 ≤ k) :
    fibPartitionBelow (2 * k - 1) (fib k ^ 2 - 1) = fib k ∧
    fibPartitionBelow (2 * k) (fib (2 * k) + (fib k ^ 2 - 1)) = fib (k - 1) ∧
    fibPartitionBelow (2 * k + 1) (fib (2 * k + 1) + (fib k ^ 2 - 1)) = fib k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 => omega
    | 2 =>
      rw [show fib 2 ^ 2 - 1 = 0 by decide]
      refine ⟨by simp, ?_, ?_⟩
      · simpa [show fib (2 - 1) = 1 by decide] using fibPartitionBelow_4_fib_4
      · simpa [show fib 2 = 1 by decide] using fibPartitionBelow_5_fib_5
    | 3 =>
      have h0 : fibPartitionBelow 3 0 = 1 := by simp
      have ha := fibPartitionBelow_add_two_fib_add_lt (m := 2) (n := 0) (by decide)
      have hb := fibPartitionBelow_add_three_fib_add_two (m := 2) (n := 0) (by decide)
      have hc := fibPartitionBelow_add_four_fib_add_two (m := 2) (n := 0) (by decide)
      simp only [Nat.reduceAdd] at ha hb hc
      rw [h0] at ha hc
      rw [fibPartitionBelow_4_fib_4] at ha hb hc
      rw [show fib 4 + 0 = 3 by decide] at ha hb hc
      rw [show fib 3 ^ 2 - 1 = 3 by decide]
      refine ⟨?_, ?_, ?_⟩
      · simpa [show fib 3 = 2 by decide] using ha
      · simpa [show fib (3 - 1) = 1 by decide] using hb
      · simpa [show fib 3 = 2 by decide] using hc
    | j + 4 =>
      have hprev := ih (j + 2) (by omega) (by omega)
      set m := 2 * (j + 2) - 2
      have hm_eq : m = 2 * j + 2 := by omega
      set n := fib (j + 2) ^ 2 - 1
      have hlt0 : n < fib (m + 1) := by
        have h := fib_sq_sub_one_lt_fib (j + 2) (by omega)
        rwa [show 2 * (j + 2) - 1 = m + 1 by omega] at h
      have hlt1 : n < fib (m + 2) := lt_of_lt_of_le hlt0 (fib_mono (by omega))
      have hlt2 : n < fib (m + 3) := lt_of_lt_of_le hlt0 (fib_mono (by omega))
      have hm1 : fibPartitionBelow (m + 1) n = fib (j + 2) := by
        rw [show m + 1 = 2 * (j + 2) - 1 by omega]
        exact hprev.1
      have hm2 : fibPartitionBelow (m + 2) (fib (m + 2) + n) = fib (j + 1) := by
        rw [show m + 2 = 2 * (j + 2) by omega]
        exact hprev.2.1
      have hm3 : fibPartitionBelow (m + 3) (fib (m + 3) + n) = fib (j + 2) := by
        rw [show m + 3 = 2 * (j + 2) + 1 by omega]
        exact hprev.2.2
      have hx_s1 : fibPartitionBelow (m + 2) n = fib (j + 2) := by
        rw [fibPartitionBelow_succ_lt hlt0, hm1]
      have hz_s1 : fibPartitionBelow (m + 4) (fib (m + 4) + n) = fib (j + 3) := by
        rw [fibPartitionBelow_add_three_fib_add hlt0, hm1, hm2]
        have : fib (j + 1) + fib (j + 2) = fib (j + 3) := (fib_add_two).symm
        omega
      have hx_s2 : fibPartitionBelow (m + 3) n = fib (j + 2) := by
        rw [fibPartitionBelow_succ_lt hlt1, hx_s1]
      have hfib_sum : fib (m + 4) + n = fib (j + 4) ^ 2 - 1 := by
        have hfib2 := fib_two_mul_add_two_add_fib_sq (j + 2)
        have hpos2 : 1 ≤ fib (j + 2) ^ 2 :=
          Nat.one_le_pow 2 _ (fib_pos.mpr (by omega : 0 < j + 2))
        have hpos4 : 1 ≤ fib (j + 4) ^ 2 :=
          Nat.one_le_pow 2 _ (fib_pos.mpr (by omega : 0 < j + 4))
        rw [show 2 * (j + 2) + 2 = m + 4 by omega] at hfib2
        change fib (m + 4) + (fib (j + 2) ^ 2 - 1) = fib (j + 4) ^ 2 - 1
        rw [show j + 2 + 2 = j + 4 by omega] at hfib2
        omega
      have hx_fin := fibPartitionBelow_add_two_fib_add_lt (m := m + 2) (n := n) hlt2
      have hy_fin := fibPartitionBelow_add_three_fib_add_two (m := m + 2) (n := n) hlt2
      have hz_fin := fibPartitionBelow_add_four_fib_add_two (m := m + 2) (n := n) hlt2
      simp only [Nat.add_assoc, Nat.reduceAdd] at hx_fin hy_fin hz_fin
      rw [hx_s2] at hx_fin hz_fin
      rw [hz_s1, hfib_sum] at hx_fin hy_fin hz_fin
      have hrec4 : fib (j + 2) + fib (j + 3) = fib (j + 4) := (fib_add_two).symm
      rw [show 2 * (j + 4) - 1 = m + 5 by omega, show 2 * (j + 4) + 1 = m + 7 by omega,
        show 2 * (j + 4) = m + 6 by omega, show j + 4 - 1 = j + 3 by omega]
      refine ⟨?_, ?_, ?_⟩
      · rw [hx_fin, hrec4]
      · exact hy_fin
      · rw [hz_fin, hrec4]

/-- Stockmeyer's equality family: $R(F_k^2 - 1) = F_k$ for every integer $k \ge 2$. -/
theorem fibPartition_fib_sq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    fibPartition (fib k ^ 2 - 1) = fib k := by
  have hlt := fib_sq_sub_one_lt_fib k hk
  rw [← fibPartitionBelow_eq_fibPartition hlt]
  exact (fibPartitionBelow_fib_sq_triple hk).1

/-! ### Converse of Stockmeyer's equality criterion -/

private lemma fib_two_mul_add_two_sq_sub_one {k : ℕ} (hk : 2 ≤ k) :
    fib (2 * k + 2) + (fib k ^ 2 - 1) = fib (k + 2) ^ 2 - 1 := by
  have hfib2 := fib_two_mul_add_two_add_fib_sq k
  have hposk : 1 ≤ fib k ^ 2 := Nat.one_le_pow 2 _ (fib_pos.mpr (by omega))
  omega

private lemma contradiction_step_two_c2 {x y F1 F2 F3 F4 F5 : ℕ}
    (hB1 : 2 * x * y + y ^ 2 ≤ F2) (hC1 : x ^ 2 + 2 * x * y ≤ F2)
    (hE1 : x ^ 2 + y ^ 2 ≤ F1) (hF1 : 1 ≤ F1)
    (hf3 : F3 = F1 + F2) (hf4 : F4 = F2 + F3) (hf5 : F5 = F3 + F4)
    (hxy : 3 * (x + y) ^ 2 = F5) : False := by
  have _hsq : 2 * (x + y) ^ 2 = (2 * x * y + y ^ 2) + (x ^ 2 + 2 * x * y) + (x ^ 2 + y ^ 2) := by
    ring
  have h6 : 6 * (x + y) ^ 2 ≤ 6 * F2 + 3 * F1 := by linarith
  have _hF5_6 : 2 * F5 = 6 * F2 + 4 * F1 := by omega
  omega

private lemma stockInv_c2_eq_imp {m n : ℕ} (hn : n < fib (m + 1))
    (heq : fibPartitionBelow (m + 1) n ^ 2 +
      2 * fibPartitionBelow (m + 1) n * fibPartitionBelow (m + 3) (fib (m + 3) + n) =
      fib (m + 3)) :
    m = 1 ∧ n = 0 := by
  match m with
  | 0 =>
    have hf1 : fib (0 + 1) = 1 := by decide
    have hn0 : n = 0 := by omega
    subst hn0
    have hx : fibPartitionBelow 1 0 = 1 := by simp
    have hz : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
      rw [add_zero, show fib 3 = 2 by decide]
      exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
    simp only [Nat.zero_add] at heq
    rw [hx, hz] at heq
    norm_num [show fib 3 = 2 by decide] at heq
  | 1 =>
    have hf2 : fib (1 + 1) = 1 := by decide
    have hn0 : n = 0 := by omega
    exact ⟨rfl, hn0⟩
  | m' + 2 =>
    exfalso
    rcases lt_or_ge n (fib (m' + 2)) with hlt | hge
    · have hprev := stockInv_fibPartitionBelow (m' + 1) n hlt
      rcases hprev with ⟨_, hB1, _, hC1, _, hD1, _, _, _⟩
      simp only [Nat.add_assoc, Nat.reduceAdd] at hB1 hC1 hD1 heq
      rw [fibPartitionBelow_succ_lt hlt, fibPartitionBelow_add_three_fib_add hlt] at heq
      simp only [Nat.add_assoc, Nat.reduceAdd] at heq
      set x := fibPartitionBelow (m' + 2) n
      set y := fibPartitionBelow (m' + 3) (fib (m' + 3) + n)
      have hf5 : fib (m' + 5) = fib (m' + 3) + fib (m' + 4) := fib_add_two
      have hid : (x ^ 2 + 2 * x * y) + (2 * x ^ 2 + 2 * x * y + y ^ 2) =
          (x ^ 2 + 2 * x * (x + y)) + (2 * x * y + y ^ 2) := by ring
      have hy_sq0 : y ^ 2 = 0 := by nlinarith only [hB1, hC1, hD1, heq, hf5, hid]
      have hy0 : y = 0 := by
        rcases eq_or_ne y 0 with hy0 | hne
        · exact hy0
        · have : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y (Nat.pos_of_ne_zero hne)
          omega
      rw [hy0] at hC1 hD1 heq
      have hf4 : fib (m' + 4) = fib (m' + 2) + fib (m' + 3) := fib_add_two
      have hlt_fib : fib (m' + 2) < fib (m' + 3) := fib_lt_fib_succ (by omega)
      have h3x2 : 3 * x ^ 2 = fib (m' + 5) := by linarith
      have _hx2_le : x ^ 2 ≤ fib (m' + 3) := by linarith
      have _hx2_2_le : 2 * x ^ 2 ≤ fib (m' + 4) := by linarith
      omega
    · let r := n - fib (m' + 2)
      have hf3 : fib (m' + 2 + 1) = fib (m' + 1) + fib (m' + 2) := fib_add_two
      have hr_lt : r < fib (m' + 1) := by omega
      have hn_eq : fib (m' + 2) + r = n := by omega
      have hprev := stockInv_fibPartitionBelow m' r hr_lt
      rcases hprev with ⟨_, hB1, _, hC1, _, _, _, hE1, _⟩
      set x := fibPartitionBelow (m' + 1) r
      set y := fibPartitionBelow (m' + 2) (fib (m' + 2) + r)
      simp only [Nat.add_assoc, Nat.reduceAdd] at heq
      rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt,
        fibPartitionBelow_add_four_fib_add_two hr_lt] at heq
      have hF1 : 1 ≤ fib (m' + 1) := fib_pos.mpr (by omega)
      have hf3' : fib (m' + 3) = fib (m' + 1) + fib (m' + 2) := fib_add_two
      have hf4 : fib (m' + 4) = fib (m' + 2) + fib (m' + 3) := fib_add_two
      have hf5 : fib (m' + 5) = fib (m' + 3) + fib (m' + 4) := fib_add_two
      have h3 : 3 * (x + y) ^ 2 = fib (m' + 5) := by linarith
      exact contradiction_step_two_c2 hB1 hC1 hE1 hF1 hf3' hf4 hf5 h3

private lemma stockInv_b2_eq_imp_c1_eq {m n : ℕ} (hm : 2 ≤ m) (hn : n < fib (m + 1))
    (heq : 2 * fibPartitionBelow (m + 1) n * fibPartitionBelow (m + 3) (fib (m + 3) + n) +
      fibPartitionBelow (m + 3) (fib (m + 3) + n) ^ 2 = fib (m + 3)) :
    n < fib m ∧
      fibPartitionBelow m n ^ 2 +
        2 * fibPartitionBelow m n * fibPartitionBelow (m + 1) (fib (m + 1) + n) =
      fib (m + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  rcases lt_or_ge n (fib (m' + 2)) with hlt | hge
  · refine ⟨hlt, ?_⟩
    have hprev := stockInv_fibPartitionBelow (m' + 1) n hlt
    rcases hprev with ⟨_, _, _, hC1, _, hD1, _, _, _⟩
    simp only [Nat.add_assoc, Nat.reduceAdd] at hC1 hD1 heq ⊢
    rw [fibPartitionBelow_succ_lt hlt, fibPartitionBelow_add_three_fib_add hlt] at heq
    simp only [Nat.add_assoc, Nat.reduceAdd] at heq
    set x := fibPartitionBelow (m' + 2) n
    set y := fibPartitionBelow (m' + 3) (fib (m' + 3) + n)
    have hf5 : fib (m' + 5) = fib (m' + 3) + fib (m' + 4) := fib_add_two
    have _hid : 2 * x * (x + y) + (x + y) ^ 2 =
        (x ^ 2 + 2 * x * y) + (2 * x ^ 2 + 2 * x * y + y ^ 2) := by ring
    change x ^ 2 + 2 * x * y = fib (m' + 3)
    linarith
  · exfalso
    let r := n - fib (m' + 2)
    have hf3 : fib (m' + 2 + 1) = fib (m' + 1) + fib (m' + 2) := fib_add_two
    have hr_lt : r < fib (m' + 1) := by omega
    have hn_eq : fib (m' + 2) + r = n := by omega
    have hprev := stockInv_fibPartitionBelow m' r hr_lt
    rcases hprev with ⟨_, hB1, _, hC1, _, _, _, hE1, _⟩
    set x := fibPartitionBelow (m' + 1) r
    set y := fibPartitionBelow (m' + 2) (fib (m' + 2) + r)
    simp only [Nat.add_assoc, Nat.reduceAdd] at heq
    rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt,
      fibPartitionBelow_add_four_fib_add_two hr_lt] at heq
    have hF1 : 1 ≤ fib (m' + 1) := fib_pos.mpr (by omega)
    have hf3' : fib (m' + 3) = fib (m' + 1) + fib (m' + 2) := fib_add_two
    have hf4 : fib (m' + 4) = fib (m' + 2) + fib (m' + 3) := fib_add_two
    have hf5 : fib (m' + 5) = fib (m' + 3) + fib (m' + 4) := fib_add_two
    have h3 : 3 * (x + y) ^ 2 = fib (m' + 5) := by linarith
    exact contradiction_step_two_c2 hB1 hC1 hE1 hF1 hf3' hf4 hf5 h3

private lemma stockInv_b1_eq_imp {m n : ℕ} (hn : n < fib (m + 1))
    (heq : 2 * fibPartitionBelow (m + 1) n * fibPartitionBelow (m + 2) (fib (m + 2) + n) +
      fibPartitionBelow (m + 2) (fib (m + 2) + n) ^ 2 = fib (m + 2)) :
    (m = 2 ∧ n = 0) ∨ ∃ k : ℕ, 2 ≤ k ∧ m = 2 * k ∧ n = fib k ^ 2 - 1 := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    match m with
    | 0 =>
      have hf1 : fib (0 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      subst hn0
      have hx : fibPartitionBelow 1 0 = 1 := by simp
      have hy : fibPartitionBelow 2 (fib 2 + 0) = 0 := by
        rw [add_zero, show fib 2 = 1 by decide]
        exact fibPartitionBelow_le_two_eq_zero (by omega) one_pos
      simp only [Nat.zero_add] at heq
      rw [hx, hy] at heq
      norm_num [show fib 2 = 1 by decide] at heq
    | 1 =>
      have hf2 : fib (1 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      subst hn0
      have hy : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
        rw [add_zero, show fib 3 = 2 by decide]
        exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
      simp only [Nat.reduceAdd] at heq
      rw [hy] at heq
      norm_num [show fib 3 = 2 by decide] at heq
    | 2 =>
      rcases eq_or_ne n 0 with rfl | hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso
        have hf3 : fib (2 + 1) = 2 := by decide
        have hn1 : n = 1 := by omega
        subst hn1
        have hlt0 : (0 : ℕ) < fib 1 := by decide
        have hb := fibPartitionBelow_add_three_fib_add_two hlt0
        simp only [Nat.reduceAdd] at hb
        rw [fibPartitionBelow_le_two_eq_zero (M := 2) (n := fib 2 + 0) (by omega)
          (by rw [add_zero, show fib 2 = 1 by decide]; exact one_pos)] at hb
        rw [show fib 4 + (fib 2 + 0) = fib 4 + 1 by decide] at hb
        simp only [Nat.reduceAdd] at heq
        rw [hb] at heq
        norm_num [show fib 4 = 3 by decide] at heq
    | 3 =>
      exfalso
      rcases lt_or_ge n (fib 3) with hlt3 | hge3
      · rw [fibPartitionBelow_succ_lt hlt3] at heq
        have hb2 := stockInv_b2_eq_imp_c1_eq (m := 2) (by omega) hlt3 heq
        rcases lt_or_ge n (fib 2) with hlt2 | hge2
        · have hf2 : fib 2 = 1 := by decide
          have hn0 : n = 0 := by omega
          subst hn0
          have h1 : fibPartitionBelow 2 0 = 1 := by simp
          have h2 : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
            rw [add_zero, show fib 3 = 2 by decide]
            exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
          have h3 := hb2.2
          rw [h1, h2] at h3
          norm_num [show fib 3 = 2 by decide] at h3
        · have _hf2 : fib 2 = 1 := by decide
          have _hf3 : fib 3 = 2 := by decide
          omega
      · have hf3 : fib 3 = 2 := by decide
        have hf4 : fib (3 + 1) = 3 := by decide
        have hn2 : n = 2 := by omega
        subst hn2
        have hlt1 : (0 : ℕ) < fib 2 := by decide
        have ha := fibPartitionBelow_add_two_fib_add_lt (m := 1) (n := 0) hlt1
        have hb := fibPartitionBelow_add_three_fib_add_two (m := 1) (n := 0) hlt1
        simp only [Nat.reduceAdd] at ha hb
        have hy1 : fibPartitionBelow 3 (fib 3 + 0) = 0 := by
          rw [add_zero, show fib 3 = 2 by decide]
          exact fibPartitionBelow_eq_zero_of_lt (M := 3) (by omega) (by decide)
        rw [show fibPartitionBelow 2 0 = 1 by simp, hy1] at ha
        rw [hy1] at hb
        rw [show fib 3 + 0 = 2 by decide] at ha hb
        simp only [Nat.reduceAdd] at heq
        rw [ha, hb] at heq
        norm_num [show fib 5 = 5 by decide] at heq
    | m' + 4 =>
      rcases lt_or_ge n (fib (m' + 4)) with hlt4 | hge4
      · rw [fibPartitionBelow_succ_lt hlt4] at heq
        obtain ⟨hlt3, hc1⟩ := stockInv_b2_eq_imp_c1_eq (m := m' + 3) (by omega) hlt4 heq
        rcases lt_or_ge n (fib (m' + 2)) with hlt2 | hge2
        · simp only [Nat.add_assoc, Nat.reduceAdd] at hc1
          rw [fibPartitionBelow_succ_lt hlt2] at hc1
          obtain ⟨hm1, rfl⟩ := stockInv_c2_eq_imp hlt2 hc1
          have hm'0 : m' = 0 := by omega
          subst hm'0
          exact Or.inr ⟨2, le_rfl, by norm_num, by decide⟩
        · let r := n - fib (m' + 2)
          have hf3 : fib (m' + 3) = fib (m' + 1) + fib (m' + 2) := fib_add_two
          have hr_lt : r < fib (m' + 1) := by omega
          have hn_eq : fib (m' + 2) + r = n := by omega
          have hprev := stockInv_fibPartitionBelow m' r hr_lt
          rcases hprev with ⟨_, hB1, _, _, _, _, _, hE1, _⟩
          simp only [Nat.add_assoc, Nat.reduceAdd] at hc1
          rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt,
            fibPartitionBelow_add_three_fib_add_two hr_lt] at hc1
          set x := fibPartitionBelow (m' + 1) r
          set y := fibPartitionBelow (m' + 2) (fib (m' + 2) + r)
          have hf4 : fib (m' + 4) = fib (m' + 2) + fib (m' + 3) := fib_add_two
          have hid : (x + y) ^ 2 + 2 * (x + y) * y = (x ^ 2 + y ^ 2) + 2 * (2 * x * y + y ^ 2) := by
            ring
          have hb1_r : 2 * x * y + y ^ 2 = fib (m' + 2) := by linarith
          rcases ih m' (by omega) hr_lt hb1_r with ⟨hm'_eq, hr0⟩ | ⟨k, hk, hm'_eq, hr_eq⟩
          · subst hm'_eq
            refine Or.inr ⟨3, by omega, by norm_num, ?_⟩
            rw [hr0] at hn_eq
            rw [← hn_eq]
            decide
          · subst hm'_eq
            refine Or.inr ⟨k + 2, by omega, by omega, ?_⟩
            rw [← hn_eq, hr_eq, fib_two_mul_add_two_sq_sub_one hk]
      · exfalso
        let r := n - fib (m' + 4)
        have hf5 : fib (m' + 4 + 1) = fib (m' + 3) + fib (m' + 4) := fib_add_two
        have hr_lt : r < fib (m' + 3) := by omega
        have hn_eq : fib (m' + 4) + r = n := by omega
        have hprev := stockInv_fibPartitionBelow (m' + 2) r hr_lt
        rcases hprev with ⟨_, hB1, _, _, _, _, _, hE1, _⟩
        simp only [Nat.add_assoc, Nat.reduceAdd] at hB1 hE1 heq
        rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt,
          fibPartitionBelow_add_three_fib_add_two hr_lt] at heq
        simp only [Nat.add_assoc, Nat.reduceAdd] at heq
        set x := fibPartitionBelow (m' + 3) r
        set y := fibPartitionBelow (m' + 4) (fib (m' + 4) + r)
        have hf2 : 1 ≤ fib (m' + 2) := fib_pos.mpr (by omega)
        have hf4 : fib (m' + 4) = fib (m' + 2) + fib (m' + 3) := fib_add_two
        have hf5' : fib (m' + 5) = fib (m' + 3) + fib (m' + 4) := fib_add_two
        have hf6 : fib (m' + 6) = fib (m' + 4) + fib (m' + 5) := fib_add_two
        have hid : 2 * (x + y) * y + y ^ 2 + 2 * x ^ 2 =
            (2 * x * y + y ^ 2) + 2 * (x ^ 2 + y ^ 2) := by ring
        have _hle_sum : 2 * (x + y) * y + y ^ 2 ≤ (2 * x * y + y ^ 2) + 2 * (x ^ 2 + y ^ 2) :=
          hid ▸ Nat.le_add_right _ _
        omega

private lemma stockInv_a_eq_imp (m n : ℕ) (hn : n < fib (m + 1))
    (heq : fibPartitionBelow (m + 1) n ^ 2 = n + 1) :
    ∃ k : ℕ, 2 ≤ k ∧ n = fib k ^ 2 - 1 := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    match m with
    | 0 =>
      have hf1 : fib (0 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      exact ⟨2, le_rfl, by subst hn0; decide⟩
    | 1 =>
      have hf2 : fib (1 + 1) = 1 := by decide
      have hn0 : n = 0 := by omega
      exact ⟨2, le_rfl, by subst hn0; decide⟩
    | m' + 2 =>
      rcases lt_or_ge n (fib (m' + 2)) with hlt | hge
      · rw [fibPartitionBelow_succ_lt hlt] at heq
        exact ih (m' + 1) (by omega) n hlt heq
      · let r := n - fib (m' + 2)
        have hf3 : fib (m' + 2 + 1) = fib (m' + 1) + fib (m' + 2) := fib_add_two
        have hr_lt : r < fib (m' + 1) := by omega
        have hn_eq : fib (m' + 2) + r = n := by omega
        have hprev := stockInv_fibPartitionBelow m' r hr_lt
        rcases hprev with ⟨hA, hB1, _, _, _, _, _, _, _⟩
        simp only [Nat.add_assoc, Nat.reduceAdd] at heq
        rw [← hn_eq, fibPartitionBelow_add_two_fib_add_lt hr_lt] at heq
        set x := fibPartitionBelow (m' + 1) r
        set y := fibPartitionBelow (m' + 2) (fib (m' + 2) + r)
        have hid : (x + y) ^ 2 = x ^ 2 + (2 * x * y + y ^ 2) := by ring
        have hb1_r : 2 * x * y + y ^ 2 = fib (m' + 2) := by linarith
        rcases stockInv_b1_eq_imp hr_lt hb1_r with ⟨hm'_eq, hr0⟩ | ⟨k, hk, hm'_eq, hr_eq⟩
        · subst hm'_eq
          refine ⟨3, by omega, ?_⟩
          rw [hr0] at hn_eq
          rw [← hn_eq]
          decide
        · subst hm'_eq
          refine ⟨k + 2, by omega, ?_⟩
          rw [← hn_eq, hr_eq, fib_two_mul_add_two_sq_sub_one hk]

/-- Characterization of Stockmeyer's equality (integer-square form): $R(n)^2 = n + 1$ if and only
if $n = F_k^2 - 1$ for some integer $k \ge 2$. -/
theorem fibPartition_sq_eq_iff (n : ℕ) :
    fibPartition n ^ 2 = n + 1 ↔ ∃ k : ℕ, 2 ≤ k ∧ n = fib k ^ 2 - 1 := by
  constructor
  · intro heq
    have hn_lt : n < fib (n + 2) := by
      have hle : n + 2 ≤ fib (n + 2) + 1 := le_fib_add_one (n + 2)
      omega
    rw [← fibPartitionBelow_eq_fibPartition hn_lt] at heq
    exact stockInv_a_eq_imp (n + 1) n hn_lt heq
  · rintro ⟨k, hk, rfl⟩
    rw [fibPartition_fib_sq_sub_one hk]
    have hpos : 1 ≤ fib k ^ 2 := Nat.one_le_pow 2 _ (fib_pos.mpr (by omega))
    omega

/-- Stockmeyer's equality characterization over $\mathbb{R}$: $R(n) = \sqrt{n + 1}$ if and only if
$n = F_k^2 - 1$ for some integer $k \ge 2$. -/
theorem fibPartition_eq_sqrt_iff (n : ℕ) :
    (fibPartition n : ℝ) = Real.sqrt ((n : ℝ) + 1) ↔ ∃ k : ℕ, 2 ≤ k ∧ n = fib k ^ 2 - 1 := by
  rw [← fibPartition_sq_eq_iff]
  constructor
  · intro h
    have hsq : ((fibPartition n : ℝ) ^ 2) = (n : ℝ) + 1 := by
      rw [h, Real.sq_sqrt (by positivity)]
    exact_mod_cast hsq
  · intro h
    have hsq : ((fibPartition n : ℝ) ^ 2) = (n : ℝ) + 1 := by exact_mod_cast h
    rw [← hsq, Real.sqrt_sq (Nat.cast_nonneg _)]

end PaperLib.Nat
