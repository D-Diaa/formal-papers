module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic

/-!
# Simplicial Polytopic Numbers and Their Generating Functions

This module defines the simplicial $d$-polytopic numbers
$\mathrm{P}_n^d = \binom{n + d - 1}{d}$ (`Nat.simplicialPolytopic`), connects them to Mathlib's
multiset binomial coefficient `Nat.multichoose (d + 1) n` and rising factorials `ascPochhammer`,
evaluates the low-dimensional families $1 \le d \le 5$ (natural, triangular, tetrahedral,
pentachoron, and hexateron numbers), and establishes the ordinary and signed complex generating
functions on the open unit disk.

## Main declarations

* `Nat.simplicialPolytopic`, `Nat.simplicialPolytopic_def`,
  `Nat.simplicialPolytopic_zero_of_pos`, `Nat.simplicialPolytopic_succ_eq_multichoose`,
  `Nat.factorial_mul_simplicialPolytopic`, `Nat.simplicialPolytopic_eq_ascPochhammer`:
  simplicial $d$-polytopic numbers and their multichoose, factorial, and rising-factorial
  identities.
* `Nat.simplicialPolytopic_one`, `Nat.simplicialPolytopic_two`,
  `Nat.simplicialPolytopic_three`, `Nat.simplicialPolytopic_four`,
  `Nat.simplicialPolytopic_five`: closed-form formulas for $1 \le d \le 5$.
* `Complex.hasSum_simplicialPolytopic`, `Complex.hasSum_signed_simplicialPolytopic`:
  ordinary generating function $\sum_{n=1}^{\infty} \mathrm{P}_n^d w^n = \frac{w}{(1 - w)^{d+1}}$
  for all $d \in \mathbb{N}$ and $\|w\| < 1$, and its signed version for $d \ge 1$ and
  $\varepsilon^2 = 1$.
-/

@[expose] public section

namespace Nat

open scoped Nat

/-- The $n$-th simplicial $d$-polytopic number $\mathrm{P}_n^d = \binom{n + d - 1}{d}$. -/
def simplicialPolytopic (d n : ℕ) : ℕ :=
  Nat.choose (n + d - 1) d

/-- Definitional unfolding lemma for `Nat.simplicialPolytopic`. -/
theorem simplicialPolytopic_def (d n : ℕ) :
    simplicialPolytopic d n = Nat.choose (n + d - 1) d :=
  rfl

/-- For positive dimension $d \ge 1$, the $0$-th simplicial $d$-polytopic number is $0$. -/
@[simp]
theorem simplicialPolytopic_zero_of_pos {d : ℕ} (hd : 1 ≤ d) :
    simplicialPolytopic d 0 = 0 := by
  rw [simplicialPolytopic_def, zero_add]
  exact Nat.choose_eq_zero_of_lt (Nat.sub_lt hd one_pos)

/-- Connection between `Nat.simplicialPolytopic` and `Nat.multichoose`: for all $d, n \in
\mathbb{N}$, $\mathrm{P}_{n+1}^d = \left(\!\binom{d+1}{n}\!\right)$. -/
theorem simplicialPolytopic_succ_eq_multichoose (d n : ℕ) :
    simplicialPolytopic d (n + 1) = Nat.multichoose (d + 1) n := by
  rw [simplicialPolytopic_def, Nat.multichoose_eq,
    show n + 1 + d - 1 = d + n by omega,
    show d + 1 + n - 1 = d + n by omega]
  exact Nat.choose_symm_add

/-- Factorial identity $d! \cdot \mathrm{P}_n^d = \prod_{i=0}^{d-1} (n + i)$. -/
theorem factorial_mul_simplicialPolytopic (d n : ℕ) :
    d ! * simplicialPolytopic d n = ∏ i ∈ Finset.range d, (n + i) := by
  cases d with
  | zero => simp [simplicialPolytopic_def]
  | succ d =>
    cases n with
    | zero =>
      rw [simplicialPolytopic_zero_of_pos (Nat.succ_pos d), mul_zero,
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos d)) (add_zero 0)]
    | succ n =>
      rw [simplicialPolytopic_def, show n + 1 + (d + 1) - 1 = n + (d + 1) by omega,
        ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
        ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hid : i < d + 1 := Finset.mem_range.mp hi
      omega

/-- Rising-factorial (Pochhammer) formula for simplicial polytopic numbers:
$\mathrm{P}_n^d = \frac{n^{(d)}}{d!}$ over $\mathbb{Q}$. -/
theorem simplicialPolytopic_eq_ascPochhammer (d n : ℕ) :
    (simplicialPolytopic d n : ℚ) = (ascPochhammer ℚ d).eval (n : ℚ) / (d ! : ℚ) := by
  have hpoch : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((n : ℚ) + i) = (ascPochhammer ℚ m).eval (n : ℚ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
  have hnat : (d ! : ℚ) * (simplicialPolytopic d n : ℚ) =
      ∏ i ∈ Finset.range d, ((n : ℚ) + i) := by
    exact_mod_cast factorial_mul_simplicialPolytopic d n
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), mul_comm, hnat, hpoch d]

private lemma simplicialPolytopic_eq_prod_div (d n : ℕ) :
    simplicialPolytopic d n = (∏ i ∈ Finset.range d, (n + i)) / d ! :=
  Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero d)
    (factorial_mul_simplicialPolytopic d n)

/-- For $d = 1$, simplicial $1$-polytopic numbers are the natural numbers $\mathrm{P}_n^1 = n$. -/
@[simp]
theorem simplicialPolytopic_one (n : ℕ) : simplicialPolytopic 1 n = n := by
  simp [simplicialPolytopic_def]

/-- For $d = 2$, simplicial $2$-polytopic numbers are the triangular numbers
$\mathrm{P}_n^2 = n(n+1)/2$. -/
theorem simplicialPolytopic_two (n : ℕ) :
    simplicialPolytopic 2 n = n * (n + 1) / 2 := by
  rw [simplicialPolytopic_eq_prod_div 2 n, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num [mul_assoc]

/-- For $d = 3$, simplicial $3$-polytopic numbers are the tetrahedral numbers
$\mathrm{P}_n^3 = n(n+1)(n+2)/6$. -/
theorem simplicialPolytopic_three (n : ℕ) :
    simplicialPolytopic 3 n = n * (n + 1) * (n + 2) / 6 := by
  rw [simplicialPolytopic_eq_prod_div 3 n, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  norm_num [mul_assoc]

/-- For $d = 4$, simplicial $4$-polytopic numbers are the pentachoron numbers
$\mathrm{P}_n^4 = n(n+1)(n+2)(n+3)/24$. -/
theorem simplicialPolytopic_four (n : ℕ) :
    simplicialPolytopic 4 n = n * (n + 1) * (n + 2) * (n + 3) / 24 := by
  rw [simplicialPolytopic_eq_prod_div 4 n, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  norm_num [mul_assoc]

/-- For $d = 5$, simplicial $5$-polytopic numbers are the hexateron numbers
$\mathrm{P}_n^5 = n(n+1)(n+2)(n+3)(n+4)/120$. -/
theorem simplicialPolytopic_five (n : ℕ) :
    simplicialPolytopic 5 n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) / 120 := by
  rw [simplicialPolytopic_eq_prod_div 5 n, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num [mul_assoc]

end Nat

namespace Complex

/-- Ordinary generating function for simplicial $d$-polytopic numbers for all $d \in \mathbb{N}$
and $\|w\| < 1$: $\sum_{n=1}^{\infty} \binom{n+d-1}{d} w^n = \frac{w}{(1 - w)^{d+1}}$. -/
theorem hasSum_simplicialPolytopic (d : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.simplicialPolytopic d (n + 1) : ℂ) * w ^ (n + 1))
      (w / (1 - w) ^ (d + 1)) := by
  have hball : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hw
  have hfps := ((Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero d).hasSum hball).mul_left w
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    mul_one_div] at hfps
  refine hfps.congr_fun fun n ↦ ?_
  rw [Nat.simplicialPolytopic_def, show n + 1 + d - 1 = d + n by omega]
  ring

/-- Signed generating function for simplicial $d$-polytopic numbers ($d \ge 1$,
$\varepsilon^2 = 1$):
$\sum_{n=0}^{\infty} \varepsilon^n \binom{n+d-1}{d} w^n =
\frac{\varepsilon w}{(1 - \varepsilon w)^{d+1}}$ for $\|w\| < 1$. -/
theorem hasSum_signed_simplicialPolytopic {d : ℕ} (hd : 1 ≤ d) {ε w : ℂ}
    (hε : ε ^ 2 = 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ε ^ n * (Nat.simplicialPolytopic d n : ℂ) * w ^ n)
      (ε * w / (1 - ε * w) ^ (d + 1)) := by
  have hnorm : ‖ε * w‖ < 1 := by
    have hsq : ‖ε‖ ^ 2 = 1 := by rw [← norm_pow, hε, norm_one]
    have hε1 : ‖ε‖ = 1 := by nlinarith [norm_nonneg ε]
    rw [norm_mul, hε1, one_mul]
    exact hw
  have h1 : HasSum
      (fun n : ℕ ↦ ε ^ (n + 1) * (Nat.simplicialPolytopic d (n + 1) : ℂ) * w ^ (n + 1))
      (ε * w / (1 - ε * w) ^ (d + 1)) :=
    (hasSum_simplicialPolytopic d hnorm).congr_fun fun n ↦ by ring
  have h2 := (hasSum_nat_add_iff 1
    (f := fun n : ℕ ↦ ε ^ n * (Nat.simplicialPolytopic d n : ℂ) * w ^ n)
    (g := ε * w / (1 - ε * w) ^ (d + 1))).mp h1
  simpa [Nat.simplicialPolytopic_zero_of_pos hd] using h2

end Complex
