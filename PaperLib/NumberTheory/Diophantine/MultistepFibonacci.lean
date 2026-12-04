module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Multistep Fibonacci Numbers and Their Partial Sums

This module develops the foundational arithmetic and generating-function theory of the
**$k$-step generalized Fibonacci numbers** $F_n^{(k)}$ (`PaperLib.Nat.multistepFib k n`) and their
**restricted partial sums** $f_k(i) = \sum_{n=0}^{i} F_n^{(k)}$
(`PaperLib.Nat.multistepFibPartialSum k i`).

For $k \in \mathbb{N}$, the $k$-step Fibonacci sequence is defined by strong recursion on $n$:
$F_n^{(k)} = 0$ for $0 \le n \le k - 2$, $F_{k-1}^{(k)} = 1$ (when $k \ge 1$), and
$F_n^{(k)} = \sum_{i=1}^{k} F_{n-i}^{(k)}$ for $n \ge k$. This recovers the zero sequence at
$k = 0$, the constant-$1$ sequence at $k = 1$, Mathlib's classical Fibonacci sequence `Nat.fib`
at $k = 2$, and the Tribonacci numbers (OEIS A000073) at $k = 3$. Its restricted partial sums
$f_k(i)$ satisfy the core inhomogeneous recurrence
$f_k(j) = 1 + \sum_{i=1}^{k} f_k(j - i)$ for $k \ge 2$ and $j \ge k - 1$, specialize at $k = 2$
to $f_2(i) = F_{i+2} - 1$ and at $k = 3$ to OEIS A008937, agree with powers of $2$ throughout the
initial regime $0 \le m \le k$, and satisfy exact rational formal power series identities over any
ring $R$.

## Main declarations

* `PaperLib.Nat.multistepFib`, `PaperLib.Nat.multistepFib_def`,
  `PaperLib.Nat.multistepFib_zero_step`, `PaperLib.Nat.multistepFib_one_step`,
  `PaperLib.Nat.multistepFib_of_lt`, `PaperLib.Nat.multistepFib_pred`,
  `PaperLib.Nat.multistepFib_of_le`, `PaperLib.Nat.multistepFib_of_le_eq_sum_Ico`,
  `PaperLib.Nat.multistepFib_self`:
  the $k$-step generalized Fibonacci sequence and its evaluation and recurrence API.
* `PaperLib.Nat.multistepFib_two_eq_fib`: exact bridge to Mathlib's `Nat.fib`.
* `PaperLib.Nat.multistepFib_pos`, `PaperLib.Nat.multistepFib_pos_iff`,
  `PaperLib.Nat.multistepFib_eq_zero_iff`, `PaperLib.Nat.multistepFib_le_succ`,
  `PaperLib.Nat.multistepFib_mono`, `PaperLib.Nat.multistepFib_strictMonoOn`:
  positivity, vanishing, monotonicity, and strict monotonicity on $\mathbb{N}_{\ge k}$.
* `PaperLib.Nat.multistepFib_succ_add_sub`, `PaperLib.Nat.multistepFib_add_eq_two_pow`:
  subtraction-free doubling identity $F_{n+1}^{(k)} + F_{n-k}^{(k)} = 2 F_n^{(k)}$ and initial
  power-of-two regime $F_{k-1+m}^{(k)} = 2^{m-1}$ for $1 \le m \le k$.
* `PaperLib.Nat.multistepFib_three_add_three`, `PaperLib.Nat.multistepFib_three_zero` through
  `PaperLib.Nat.multistepFib_three_ten`: Tribonacci recurrence and concrete small values $0, 0, 1,
  1, 2, 4, 7, 13, 24, 44, 81$.
* `PaperLib.Nat.multistepFibPartialSum`, `PaperLib.Nat.multistepFibPartialSum_def`,
  `PaperLib.Nat.multistepFibPartialSum_zero_step`, `PaperLib.Nat.multistepFibPartialSum_one_step`,
  `PaperLib.Nat.multistepFibPartialSum_zero`, `PaperLib.Nat.multistepFibPartialSum_of_lt`,
  `PaperLib.Nat.multistepFibPartialSum_eq_sum_Icc`, `PaperLib.Nat.multistepFibPartialSum_pred`,
  `PaperLib.Nat.multistepFibPartialSum_succ`, `PaperLib.Nat.multistepFibPartialSum_mono`,
  `PaperLib.Nat.multistepFibPartialSum_pos`, `PaperLib.Nat.multistepFibPartialSum_pos_iff`,
  `PaperLib.Nat.multistepFibPartialSum_strictMonoOn`,
  `PaperLib.Nat.multistepFibPartialSum_succ_add_sub`:
  restricted partial sums $f_k(i)$ and their elementary, order, and doubling properties.
* `PaperLib.Nat.multistepFibPartialSum_eq_one_add_sum`,
  `PaperLib.Nat.multistepFibPartialSum_eq_one_add_sum_min`,
  `PaperLib.Nat.multistepFibPartialSum_eq_one_add_sum_Ico`: the three equivalent forms of the core
  inhomogeneous recurrence for $k \ge 2$ and $j \ge k - 1$.
* `PaperLib.Nat.multistepFibPartialSum_two_add_one`, `PaperLib.Nat.multistepFibPartialSum_two`,
  `PaperLib.Nat.multistepFibPartialSum_add_eq_two_pow`,
  `PaperLib.Nat.multistepFibPartialSum_three_two` through
  `PaperLib.Nat.multistepFibPartialSum_three_ten`: classical Fibonacci closed form, initial dyadic
  regime $f_k(k - 1 + m) = 2^m$ for $m \le k$, and OEIS A008937 small values $1, 2, 4, 8, 15, 28,
  52, 96, 177$.
* `PaperLib.PowerSeries.one_sub_sum_mul_mk_multistepFib`,
  `PaperLib.PowerSeries.one_sub_X_mul_mk_multistepFibPartialSum`,
  `PaperLib.PowerSeries.one_sub_sum_mul_one_sub_X_mul_mk_multistepFibPartialSum`: formal power
  series generating functions over an arbitrary ring `R`.
* `PaperLib.Nat.multistepFib_two_five_and_three_five`,
  `PaperLib.Nat.multistepFibPartialSum_two_six_ne_three_six`,
  `PaperLib.Nat.multistepFibPartialSum_one_zero_ne_one_add_sum`,
  `PaperLib.Nat.multistepFib_three_six_ne_two_pow`,
  `PaperLib.Nat.multistepFibPartialSum_three_six_ne_two_pow`,
  `PaperLib.PowerSeries.one_sub_sum_mul_mk_multistepFib_zero_ne`: step-size separation and
  hypothesis sharpness witnesses.
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### Multistep Fibonacci numbers -/

/-- The $k$-step generalized Fibonacci sequence $F_n^{(k)}$, defined recursively by $F_n^{(k)} = 0$
for $n + 1 < k$, $F_{k - 1}^{(k)} = 1$ for $k \ge 1$, and
$F_n^{(k)} = \sum_{i = 1}^{k} F_{n - i}^{(k)}$ for $n \ge k$. -/
@[expose]
def multistepFib (k : ℕ) : ℕ → ℕ
  | n =>
    if n + 1 < k then 0
    else if n + 1 = k then 1
    else (Finset.Icc 1 k).attach.sum fun i ↦ multistepFib k (n - i.1)
termination_by n => n
decreasing_by
  have hi := Finset.mem_Icc.mp i.2
  omega

/-- Unfolding formula for `PaperLib.Nat.multistepFib`. -/
theorem multistepFib_def (k n : ℕ) :
    multistepFib k n =
      if n + 1 < k then 0
      else if n + 1 = k then 1
      else ∑ i ∈ Finset.Icc 1 k, multistepFib k (n - i) := by
  rw [multistepFib]
  split_ifs
  · rfl
  · rfl
  · exact Finset.sum_attach (Finset.Icc 1 k) (fun i ↦ multistepFib k (n - i))

@[simp, grind =]
theorem multistepFib_zero_step (n : ℕ) : multistepFib 0 n = 0 := by
  rw [multistepFib_def]
  simp

@[simp]
theorem multistepFib_of_lt {k n : ℕ} (h : n + 1 < k) : multistepFib k n = 0 := by
  rw [multistepFib_def, ite_eq_left h]

@[simp]
theorem multistepFib_pred {k : ℕ} (hk : 1 ≤ k) : multistepFib k (k - 1) = 1 := by
  rw [multistepFib_def, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The $k$-term recurrence $F_n^{(k)} = \sum_{i=1}^{k} F_{n-i}^{(k)}$ for $n \ge k$. -/
theorem multistepFib_of_le {k n : ℕ} (h : k ≤ n) :
    multistepFib k n = ∑ i ∈ Finset.Icc 1 k, multistepFib k (n - i) := by
  rw [multistepFib_def, ite_eq_right (by omega), ite_eq_right (by omega)]

@[simp, grind =]
theorem multistepFib_one_step (n : ℕ) : multistepFib 1 n = 1 := by
  induction n with
  | zero => exact multistepFib_pred le_rfl
  | succ n ih =>
    rw [multistepFib_of_le (by omega)]
    simpa using ih

/-- Windowed recurrence $F_n^{(k)} = \sum_{r = n - k}^{n - 1} F_r^{(k)}$ for $n \ge k$. -/
theorem multistepFib_of_le_eq_sum_Ico {k n : ℕ} (h : k ≤ n) :
    multistepFib k n = ∑ r ∈ Finset.Ico (n - k) n, multistepFib k r := by
  rw [multistepFib_of_le h]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' := Finset.mem_Icc.mp hi₁
    have hi₂' := Finset.mem_Icc.mp hi₂
    omega
  · intro r hr
    have hr' := Finset.mem_Ico.mp hr
    exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

@[simp]
theorem multistepFib_self {k : ℕ} (hk : 1 ≤ k) : multistepFib k k = 1 := by
  rw [multistepFib_of_le le_rfl, Finset.sum_eq_single 1]
  · exact multistepFib_pred hk
  · intro i hi hne
    have hi' := Finset.mem_Icc.mp hi
    exact multistepFib_of_lt (by omega)
  · intro h1
    exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩) h1

/-- The $2$-step generalized Fibonacci sequence coincides identically with `Nat.fib`. -/
@[simp]
theorem multistepFib_two_eq_fib (n : ℕ) : multistepFib 2 n = fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => exact multistepFib_pred (k := 2) (by omega)
  | more n ih0 ih1 =>
    rw [multistepFib_of_le (by omega)]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega, ih0, ih1, fib_add_two]
    exact add_comm _ _

/-- Positivity of $k$-step Fibonacci numbers: $F_n^{(k)} > 0$ for $k \ge 1$ and $n \ge k - 1$. -/
theorem multistepFib_pos {k n : ℕ} (hk : 1 ≤ k) (hn : k - 1 ≤ n) : 0 < multistepFib k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [multistepFib_pred hk]
      exact Nat.zero_lt_one
    · rw [multistepFib_of_le (by omega)]
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      have hpos : 0 < multistepFib k (n - 1) := ih (n - 1) (by omega) (by omega)
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun i ↦ multistepFib k (n - i)) (fun _ _ ↦ Nat.zero_le _) h1)

/-- For $k \ge 1$, $F_n^{(k)} > 0$ if and only if $n \ge k - 1$. -/
theorem multistepFib_pos_iff {k n : ℕ} (hk : 1 ≤ k) :
    0 < multistepFib k n ↔ k - 1 ≤ n := by
  refine ⟨fun hpos ↦ ?_, multistepFib_pos hk⟩
  by_contra hnot
  have hzero : multistepFib k n = 0 := multistepFib_of_lt (by omega)
  omega

/-- For $k \ge 1$, $F_n^{(k)} = 0$ if and only if $n + 1 < k$. -/
theorem multistepFib_eq_zero_iff {k n : ℕ} (hk : 1 ≤ k) :
    multistepFib k n = 0 ↔ n + 1 < k := by
  constructor
  · intro hzero
    by_contra hnot
    have hpos : 0 < multistepFib k n := multistepFib_pos hk (by omega)
    omega
  · exact multistepFib_of_lt

/-- One-step monotonicity $F_n^{(k)} \le F_{n+1}^{(k)}$ for $k \ge 1$. -/
theorem multistepFib_le_succ {k n : ℕ} (hk : 1 ≤ k) :
    multistepFib k n ≤ multistepFib k (n + 1) := by
  by_cases hlt : n + 1 < k
  · rw [multistepFib_of_lt hlt]
    exact Nat.zero_le _
  · by_cases heq : n + 1 = k
    · have hn : n = k - 1 := by omega
      rw [heq, multistepFib_self hk, hn, multistepFib_pred hk]
    · rw [multistepFib_of_le (n := n + 1) (by omega)]
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
      simpa using Finset.single_le_sum (f := fun i ↦ multistepFib k (n + 1 - i))
        (fun _ _ ↦ Nat.zero_le _) h1

/-- For every $k \ge 1$, the $k$-step Fibonacci sequence is monotone. -/
theorem multistepFib_mono {k : ℕ} (hk : 1 ≤ k) : Monotone (multistepFib k) :=
  monotone_nat_of_le_succ fun _ ↦ multistepFib_le_succ hk

/-- For every $k \ge 2$, the $k$-step Fibonacci sequence is strictly increasing on
$\mathbb{N}_{\ge k}$. -/
theorem multistepFib_strictMonoOn {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (multistepFib k) (Set.Ici k) := by
  intro a ha b hb hab
  have ha' : k ≤ a := ha
  have hstep : multistepFib k a < multistepFib k (a + 1) := by
    rw [multistepFib_of_le (n := a + 1) (by omega)]
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 k := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum :
        multistepFib k a + multistepFib k (a - 1) ≤
          ∑ i ∈ Finset.Icc 1 k, multistepFib k (a + 1 - i) := by
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ multistepFib k (a + 1 - i)) hsub
      rw [Finset.sum_pair (by decide)] at hle
      simpa [show a + 1 - 1 = a by omega, show a + 1 - 2 = a - 1 by omega] using hle
    have hpos : 0 < multistepFib k (a - 1) := multistepFib_pos (by omega) (by omega)
    omega
  exact lt_of_lt_of_le hstep (multistepFib_mono (by omega) hab)

/-- Subtraction-free doubling identity: for $n \ge k$,
$F_{n+1}^{(k)} + F_{n-k}^{(k)} = 2 F_n^{(k)}$. -/
theorem multistepFib_succ_add_sub {k n : ℕ} (h : k ≤ n) :
    multistepFib k (n + 1) + multistepFib k (n - k) = 2 * multistepFib k n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [multistepFib_of_le_eq_sum_Ico (n := n + 1) (by omega),
      multistepFib_of_le_eq_sum_Ico h]
    have hbot :
        ∑ r ∈ Finset.Ico (n - k) (n + 1), multistepFib k r =
          multistepFib k (n - k) + ∑ r ∈ Finset.Ico (n - k + 1) (n + 1), multistepFib k r :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have htop :
        ∑ r ∈ Finset.Ico (n - k) (n + 1), multistepFib k r =
          (∑ r ∈ Finset.Ico (n - k) n, multistepFib k r) + multistepFib k n :=
      Finset.sum_Ico_succ_top (by omega) _
    have hshift : n + 1 - k = n - k + 1 := by omega
    rw [hshift]
    have hmain :
        (∑ r ∈ Finset.Ico (n - k) n, multistepFib k r) + multistepFib k n =
          2 * ∑ r ∈ Finset.Ico (n - k) n, multistepFib k r := by
      rw [← multistepFib_of_le_eq_sum_Ico h]
      omega
    omega

/-- Power-of-two initial regime: for $k \ge 1$ and $1 \le m \le k$,
$F_{k - 1 + m}^{(k)} = 2^{m - 1}$. -/
theorem multistepFib_add_eq_two_pow {k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    multistepFib k (k - 1 + m) = 2 ^ (m - 1) := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    rw [show k - 1 + 1 = k by omega, multistepFib_self hk]
    rfl
  | succ m hm ih =>
    have hrec := multistepFib_succ_add_sub (k := k) (n := k - 1 + m) (by omega)
    have hzero : multistepFib k (k - 1 + m - k) = 0 := multistepFib_of_lt (by omega)
    rw [hzero, add_zero, ih (by omega)] at hrec
    have heq1 : k - 1 + (m + 1) = k - 1 + m + 1 := by omega
    have heq2 : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [heq1, hrec, heq2, pow_succ']

/-! ### Tribonacci small values ($k = 3$, OEIS A000073) -/

/-- Three-term Tribonacci recurrence $F_{n+3}^{(3)} = F_{n+2}^{(3)} + F_{n+1}^{(3)} + F_n^{(3)}$. -/
theorem multistepFib_three_add_three (n : ℕ) :
    multistepFib 3 (n + 3) =
      multistepFib 3 (n + 2) + multistepFib 3 (n + 1) + multistepFib 3 n := by
  rw [multistepFib_of_le (by omega)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]
  omega

/-- Concrete Tribonacci value $F_0^{(3)} = 0$. -/
theorem multistepFib_three_zero : multistepFib 3 0 = 0 :=
  multistepFib_of_lt (by omega)

/-- Concrete Tribonacci value $F_1^{(3)} = 0$. -/
theorem multistepFib_three_one : multistepFib 3 1 = 0 :=
  multistepFib_of_lt (by omega)

/-- Concrete Tribonacci value $F_2^{(3)} = 1$. -/
theorem multistepFib_three_two : multistepFib 3 2 = 1 :=
  multistepFib_pred (k := 3) (by omega)

/-- Concrete Tribonacci value $F_3^{(3)} = 1$. -/
theorem multistepFib_three_three : multistepFib 3 3 = 1 :=
  multistepFib_self (k := 3) (by omega)

/-- Concrete Tribonacci value $F_4^{(3)} = 2$. -/
theorem multistepFib_three_four : multistepFib 3 4 = 2 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_three, multistepFib_three_two, multistepFib_three_one]

/-- Concrete Tribonacci value $F_5^{(3)} = 4$. -/
theorem multistepFib_three_five : multistepFib 3 5 = 4 := by
  rw [show (5 : ℕ) = 2 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_four, multistepFib_three_three, multistepFib_three_two]

/-- Concrete Tribonacci value $F_6^{(3)} = 7$. -/
theorem multistepFib_three_six : multistepFib 3 6 = 7 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_five, multistepFib_three_four, multistepFib_three_three]

/-- Concrete Tribonacci value $F_7^{(3)} = 13$. -/
theorem multistepFib_three_seven : multistepFib 3 7 = 13 := by
  rw [show (7 : ℕ) = 4 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_six, multistepFib_three_five, multistepFib_three_four]

/-- Concrete Tribonacci value $F_8^{(3)} = 24$. -/
theorem multistepFib_three_eight : multistepFib 3 8 = 24 := by
  rw [show (8 : ℕ) = 5 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_seven, multistepFib_three_six, multistepFib_three_five]

/-- Concrete Tribonacci value $F_9^{(3)} = 44$. -/
theorem multistepFib_three_nine : multistepFib 3 9 = 44 := by
  rw [show (9 : ℕ) = 6 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_eight, multistepFib_three_seven, multistepFib_three_six]

/-- Concrete Tribonacci value $F_{10}^{(3)} = 81$. -/
theorem multistepFib_three_ten : multistepFib 3 10 = 81 := by
  rw [show (10 : ℕ) = 7 + 3 from rfl, multistepFib_three_add_three,
    multistepFib_three_nine, multistepFib_three_eight, multistepFib_three_seven]

/-! ### Restricted partial sums and the inhomogeneous recurrence -/

/-- The restricted partial sum $f_k(i) = \sum_{n=0}^{i} F_n^{(k)}$ of the $k$-step generalized
Fibonacci sequence. -/
@[expose]
def multistepFibPartialSum (k i : ℕ) : ℕ :=
  ∑ n ∈ Finset.Iic i, multistepFib k n

/-- Unfolding formula for `PaperLib.Nat.multistepFibPartialSum`. -/
theorem multistepFibPartialSum_def (k i : ℕ) :
    multistepFibPartialSum k i = ∑ n ∈ Finset.Iic i, multistepFib k n :=
  rfl

@[simp, grind =]
theorem multistepFibPartialSum_zero_step (i : ℕ) : multistepFibPartialSum 0 i = 0 := by
  simp [multistepFibPartialSum_def]

@[simp, grind =]
theorem multistepFibPartialSum_one_step (i : ℕ) : multistepFibPartialSum 1 i = i + 1 := by
  simp [multistepFibPartialSum_def]

/-- Evaluation at $i = 0$: $f_k(0) = F_0^{(k)}$. -/
theorem multistepFibPartialSum_zero (k : ℕ) : multistepFibPartialSum k 0 = multistepFib k 0 := by
  rw [multistepFibPartialSum_def, ← Nat.range_succ_eq_Iic, Finset.sum_range_one]

@[simp]
theorem multistepFibPartialSum_of_lt {k i : ℕ} (h : i + 1 < k) :
    multistepFibPartialSum k i = 0 := by
  rw [multistepFibPartialSum_def]
  refine Finset.sum_eq_zero fun n hn ↦ multistepFib_of_lt ?_
  have hn' := Finset.mem_Iic.mp hn
  omega

/-- Dropping the leading zero terms: for $k \ge 1$ and $i \ge k - 1$,
$f_k(i) = \sum_{n = k - 1}^{i} F_n^{(k)}$. -/
theorem multistepFibPartialSum_eq_sum_Icc {k i : ℕ} (hk : 1 ≤ k) (hi : k - 1 ≤ i) :
    multistepFibPartialSum k i = ∑ n ∈ Finset.Icc (k - 1) i, multistepFib k n := by
  rw [multistepFibPartialSum_def, ← Nat.range_succ_eq_Iic,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hi)]
  have hzero : ∑ n ∈ Finset.range (k - 1), multistepFib k n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ multistepFib_of_lt ?_
    rw [← Nat.sub_add_cancel hk]
    exact Nat.add_lt_add_right (Finset.mem_range.mp hn) 1
  rw [hzero, zero_add]
  exact Finset.sum_congr (by ext x; simp) (fun _ _ ↦ rfl)

@[simp]
theorem multistepFibPartialSum_pred {k : ℕ} (hk : 1 ≤ k) :
    multistepFibPartialSum k (k - 1) = 1 := by
  rw [multistepFibPartialSum_eq_sum_Icc hk le_rfl, Finset.Icc_self, Finset.sum_singleton,
    multistepFib_pred hk]

/-- One-step partial-sum recurrence $f_k(i + 1) = f_k(i) + F_{i+1}^{(k)}$. -/
theorem multistepFibPartialSum_succ (k i : ℕ) :
    multistepFibPartialSum k (i + 1) = multistepFibPartialSum k i + multistepFib k (i + 1) := by
  rw [multistepFibPartialSum_def, multistepFibPartialSum_def, ← Nat.range_succ_eq_Iic,
    ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]

/-- For every $k \in \mathbb{N}$, the partial-sum sequence $i \mapsto f_k(i)$ is monotone. -/
theorem multistepFibPartialSum_mono (k : ℕ) : Monotone (multistepFibPartialSum k) :=
  monotone_nat_of_le_succ fun i ↦ by
    rw [multistepFibPartialSum_succ]
    exact Nat.le_add_right _ _

/-- Positivity of restricted partial sums: $f_k(i) > 0$ for $k \ge 1$ and $i \ge k - 1$. -/
theorem multistepFibPartialSum_pos {k i : ℕ} (hk : 1 ≤ k) (hi : k - 1 ≤ i) :
    0 < multistepFibPartialSum k i :=
  calc
    0 < 1 := Nat.zero_lt_one
    _ = multistepFibPartialSum k (k - 1) := (multistepFibPartialSum_pred hk).symm
    _ ≤ multistepFibPartialSum k i := multistepFibPartialSum_mono k hi

/-- For $k \ge 1$, $f_k(i) > 0$ if and only if $i \ge k - 1$. -/
theorem multistepFibPartialSum_pos_iff {k i : ℕ} (hk : 1 ≤ k) :
    0 < multistepFibPartialSum k i ↔ k - 1 ≤ i := by
  refine ⟨fun hpos ↦ ?_, multistepFibPartialSum_pos hk⟩
  by_contra hnot
  have hzero : multistepFibPartialSum k i = 0 := multistepFibPartialSum_of_lt (by omega)
  omega

/-- For every $k \ge 1$, the partial-sum sequence $i \mapsto f_k(i)$ is strictly increasing on
$\mathbb{N}_{\ge k - 1}$. -/
theorem multistepFibPartialSum_strictMonoOn {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (multistepFibPartialSum k) (Set.Ici (k - 1)) := by
  intro a ha b hb hab
  have ha' : k - 1 ≤ a := ha
  have hpos : 0 < multistepFib k (a + 1) := multistepFib_pos hk (by omega)
  calc
    multistepFibPartialSum k a < multistepFibPartialSum k a + multistepFib k (a + 1) :=
      Nat.lt_add_of_pos_right hpos
    _ = multistepFibPartialSum k (a + 1) := (multistepFibPartialSum_succ k a).symm
    _ ≤ multistepFibPartialSum k b := multistepFibPartialSum_mono k hab

/-- Subtraction-free doubling identity for partial sums: for $j \ge k$,
$f_k(j + 1) + f_k(j - k) = 2 f_k(j)$. -/
theorem multistepFibPartialSum_succ_add_sub {k j : ℕ} (h : k ≤ j) :
    multistepFibPartialSum k (j + 1) + multistepFibPartialSum k (j - k) =
      2 * multistepFibPartialSum k j := by
  have hsplit :
      multistepFibPartialSum k (j - k) +
          ∑ r ∈ Finset.Ico (j - k + 1) (j + 1), multistepFib k r =
        multistepFibPartialSum k j := by
    rw [multistepFibPartialSum_def, multistepFibPartialSum_def, ← Nat.range_succ_eq_Iic,
      ← Nat.range_succ_eq_Iic]
    exact Finset.sum_range_add_sum_Ico _ (by omega)
  have hfib :
      ∑ r ∈ Finset.Ico (j - k + 1) (j + 1), multistepFib k r = multistepFib k (j + 1) := by
    rw [multistepFib_of_le_eq_sum_Ico (n := j + 1) (by omega), show j + 1 - k = j - k + 1 by omega]
  rw [multistepFibPartialSum_succ]
  omega

/-- Core inhomogeneous recurrence for multistep Fibonacci partial sums: for $k \ge 2$ and
$j \ge k - 1$, $f_k(j) = 1 + \sum_{i=1}^{k} f_k(j - i)$. -/
theorem multistepFibPartialSum_eq_one_add_sum {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    multistepFibPartialSum k j = 1 + ∑ i ∈ Finset.Icc 1 k, multistepFibPartialSum k (j - i) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [multistepFibPartialSum_pred (by omega)]
    have hzero : ∑ i ∈ Finset.Icc 1 k, multistepFibPartialSum k (k - 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ multistepFibPartialSum_of_lt ?_
      have hi' := Finset.mem_Icc.mp hi
      omega
    rw [hzero, add_zero]
  | succ j hj ih =>
    rw [multistepFibPartialSum_succ, ih, multistepFib_of_le (n := j + 1) (by omega),
      add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    by_cases hij : i ≤ j
    · rw [show j + 1 - i = (j - i) + 1 by omega, multistepFibPartialSum_succ]
    · have h0a : j - i = 0 := by omega
      have h0b : j + 1 - i = 0 := by omega
      rw [h0a, h0b, multistepFib_of_lt (by omega), add_zero]

/-- Truncated-upper-limit form of the core inhomogeneous recurrence: for $k \ge 2$ and
$j \ge k - 1$, $f_k(j) = 1 + \sum_{i=1}^{\min(k, j)} f_k(j - i)$. -/
theorem multistepFibPartialSum_eq_one_add_sum_min {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    multistepFibPartialSum k j =
      1 + ∑ i ∈ Finset.Icc 1 (min k j), multistepFibPartialSum k (j - i) := by
  rw [multistepFibPartialSum_eq_one_add_sum hk hj]
  congr 1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hi'.1, le_trans hi'.2 (min_le_left k j)⟩
  · intro i hi hnot
    have hi' := Finset.mem_Icc.mp hi
    have hgt : min k j < i := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hi'.1, not_lt.mp hle⟩)
    exact multistepFibPartialSum_of_lt (by omega)

/-- Windowed form of the core inhomogeneous recurrence: for $k \ge 2$ and $j \ge k - 1$,
$f_k(j) = 1 + \sum_{r = j - k}^{j - 1} f_k(r)$. -/
theorem multistepFibPartialSum_eq_one_add_sum_Ico {k j : ℕ} (hk : 2 ≤ k) (hj : k - 1 ≤ j) :
    multistepFibPartialSum k j =
      1 + ∑ r ∈ Finset.Ico (j - k) j, multistepFibPartialSum k r := by
  rw [multistepFibPartialSum_eq_one_add_sum_min hk hj]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ j - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' := Finset.mem_Icc.mp hi₁
    have hi₂' := Finset.mem_Icc.mp hi₂
    omega
  · intro r hr
    have hr' := Finset.mem_Ico.mp hr
    exact ⟨j - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Classical Fibonacci partial-sum identity $f_2(i) + 1 = F_{i+2}$. -/
theorem multistepFibPartialSum_two_add_one (i : ℕ) :
    multistepFibPartialSum 2 i + 1 = fib (i + 2) := by
  rw [multistepFibPartialSum_def, ← Nat.range_succ_eq_Iic]
  simpa only [multistepFib_two_eq_fib] using (fib_succ_eq_succ_sum (i + 1)).symm

/-- Classical Fibonacci partial-sum closed form $f_2(i) = F_{i+2} - 1$. -/
theorem multistepFibPartialSum_two (i : ℕ) :
    multistepFibPartialSum 2 i = fib (i + 2) - 1 := by
  have h := multistepFibPartialSum_two_add_one i
  omega

/-- Power-of-two initial regime for partial sums: for $k \ge 1$ and $m \le k$,
$f_k(k - 1 + m) = 2^m$. -/
theorem multistepFibPartialSum_add_eq_two_pow {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    multistepFibPartialSum k (k - 1 + m) = 2 ^ m := by
  induction m with
  | zero =>
    simpa using multistepFibPartialSum_pred hk
  | succ m ih =>
    rw [show k - 1 + (m + 1) = (k - 1 + m) + 1 by omega, multistepFibPartialSum_succ,
      ih (by omega), show k - 1 + m + 1 = k - 1 + (m + 1) by omega,
      multistepFib_add_eq_two_pow hk (by omega) hmk]
    simp [pow_succ', two_mul]

/-! ### Tribonacci partial sums ($k = 3$, OEIS A008937) -/

/-- Concrete OEIS A008937 value $f_3(2) = 1$. -/
theorem multistepFibPartialSum_three_two : multistepFibPartialSum 3 2 = 1 :=
  multistepFibPartialSum_pred (k := 3) (by omega)

/-- Concrete OEIS A008937 value $f_3(3) = 2$. -/
theorem multistepFibPartialSum_three_three : multistepFibPartialSum 3 3 = 2 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_two, multistepFib_three_three]

/-- Concrete OEIS A008937 value $f_3(4) = 4$. -/
theorem multistepFibPartialSum_three_four : multistepFibPartialSum 3 4 = 4 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_three, multistepFib_three_four]

/-- Concrete OEIS A008937 value $f_3(5) = 8$. -/
theorem multistepFibPartialSum_three_five : multistepFibPartialSum 3 5 = 8 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_four, multistepFib_three_five]

/-- Concrete OEIS A008937 value $f_3(6) = 15$. -/
theorem multistepFibPartialSum_three_six : multistepFibPartialSum 3 6 = 15 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_five, multistepFib_three_six]

/-- Concrete OEIS A008937 value $f_3(7) = 28$. -/
theorem multistepFibPartialSum_three_seven : multistepFibPartialSum 3 7 = 28 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_six, multistepFib_three_seven]

/-- Concrete OEIS A008937 value $f_3(8) = 52$. -/
theorem multistepFibPartialSum_three_eight : multistepFibPartialSum 3 8 = 52 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_seven, multistepFib_three_eight]

/-- Concrete OEIS A008937 value $f_3(9) = 96$. -/
theorem multistepFibPartialSum_three_nine : multistepFibPartialSum 3 9 = 96 := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_eight, multistepFib_three_nine]

/-- Concrete OEIS A008937 value $f_3(10) = 177$. -/
theorem multistepFibPartialSum_three_ten : multistepFibPartialSum 3 10 = 177 := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, multistepFibPartialSum_succ,
    multistepFibPartialSum_three_nine, multistepFib_three_ten]

/-! ### Step-size separation and sharpness witnesses -/

/-- Step-size separation for `PaperLib.Nat.multistepFib`:
$F_5^{(2)} = 5$ whereas $F_5^{(3)} = 4$. -/
theorem multistepFib_two_five_and_three_five :
    multistepFib 2 5 = 5 ∧ multistepFib 3 5 = 4 := by
  refine ⟨?_, multistepFib_three_five⟩
  rw [multistepFib_two_eq_fib]
  decide

/-- Step-size separation for `PaperLib.Nat.multistepFibPartialSum`:
$f_2(6) = 20 \ne 15 = f_3(6)$. -/
theorem multistepFibPartialSum_two_six_ne_three_six :
    multistepFibPartialSum 2 6 ≠ multistepFibPartialSum 3 6 := by
  have h2 : multistepFibPartialSum 2 6 = 20 := by
    rw [multistepFibPartialSum_two]
    decide
  rw [h2, multistepFibPartialSum_three_six]
  decide

/-- Sharpness of the hypothesis $2 \le k$ in `PaperLib.Nat.multistepFibPartialSum_eq_one_add_sum`:
at $k = 1$ and $j = 0$, $f_1(0) = 1 \ne 2 = 1 + \sum_{i=1}^{1} f_1(0 - i)$. -/
theorem multistepFibPartialSum_one_zero_ne_one_add_sum :
    multistepFibPartialSum 1 0 ≠
      1 + ∑ i ∈ Finset.Icc 1 1, multistepFibPartialSum 1 (0 - i) := by
  simp

/-- Sharpness of the threshold $m \le k$ in `PaperLib.Nat.multistepFib_add_eq_two_pow`: at $k = 3$
and $m = 4$, $F_{3 - 1 + 4}^{(3)} = 7 \ne 2^{4 - 1}$. -/
theorem multistepFib_three_six_ne_two_pow :
    multistepFib 3 (3 - 1 + 4) ≠ 2 ^ (4 - 1) := by
  change multistepFib 3 6 ≠ 8
  rw [multistepFib_three_six]
  decide

/-- Sharpness of the threshold $m \le k$ in `PaperLib.Nat.multistepFibPartialSum_add_eq_two_pow`:
at $k = 3$ and $m = 4$, $f_3(3 - 1 + 4) = 15 \ne 2^4$. -/
theorem multistepFibPartialSum_three_six_ne_two_pow :
    multistepFibPartialSum 3 (3 - 1 + 4) ≠ 2 ^ 4 := by
  change multistepFibPartialSum 3 6 ≠ 16
  rw [multistepFibPartialSum_three_six]
  decide

end PaperLib.Nat

/-! ### Formal power series generating functions -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section Ring

variable {R : Type*} [Ring R]

/-- Rational generating-function identity for the $k$-step generalized Fibonacci numbers over any
ring `R`: for every $k \ge 1$,
$\bigl(1 - \sum_{i=1}^{k} X^i\bigr) \sum_{n=0}^{\infty} F_n^{(k)} X^n = X^{k - 1}$. -/
theorem one_sub_sum_mul_mk_multistepFib {k : ℕ} (hk : 1 ≤ k) :
    (1 - ∑ i ∈ Finset.Icc 1 k, (X : _root_.PowerSeries R) ^ i) *
        mk (fun n ↦ (PaperLib.Nat.multistepFib k n : R)) =
      X ^ (k - 1) := by
  ext n
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, coeff_mk, coeff_X_pow]
  have hterm :
      ∑ i ∈ Finset.Icc 1 k,
          coeff n ((X : _root_.PowerSeries R) ^ i *
            mk (fun m ↦ (PaperLib.Nat.multistepFib k m : R))) =
        ∑ i ∈ Finset.Icc 1 k,
          if i ≤ n then (PaperLib.Nat.multistepFib k (n - i) : R) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_X_pow_mul', coeff_mk]
  rw [hterm]
  by_cases hlt : n + 1 < k
  · have hsum :
        ∑ i ∈ Finset.Icc 1 k,
            (if i ≤ n then (PaperLib.Nat.multistepFib k (n - i) : R) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hin
      · rw [PaperLib.Nat.multistepFib_of_lt (by omega), _root_.Nat.cast_zero]
      · rfl
    rw [PaperLib.Nat.multistepFib_of_lt hlt, _root_.Nat.cast_zero, hsum, sub_zero,
      ite_eq_right (by omega)]
  · by_cases heq : n + 1 = k
    · have hsum :
          ∑ i ∈ Finset.Icc 1 k,
              (if i ≤ n then (PaperLib.Nat.multistepFib k (n - i) : R) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        split_ifs with hin
        · rw [PaperLib.Nat.multistepFib_of_lt (by omega), _root_.Nat.cast_zero]
        · rfl
      have hnk : n = k - 1 := by omega
      rw [hsum, sub_zero, hnk, PaperLib.Nat.multistepFib_pred hk, _root_.Nat.cast_one,
        ite_eq_left rfl]
    · have hle : k ≤ n := by omega
      have hsum :
          ∑ i ∈ Finset.Icc 1 k,
              (if i ≤ n then (PaperLib.Nat.multistepFib k (n - i) : R) else 0) =
            ∑ i ∈ Finset.Icc 1 k, (PaperLib.Nat.multistepFib k (n - i) : R) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' := Finset.mem_Icc.mp hi
        exact ite_eq_left (by omega)
      rw [hsum, PaperLib.Nat.multistepFib_of_le hle, _root_.Nat.cast_sum, sub_self,
        ite_eq_right (by omega)]

/-- Partial-sum generating-function identity over any ring `R`: for every $k \in \mathbb{N}$,
$(1 - X) \sum_{n=0}^{\infty} f_k(n) X^n = \sum_{n=0}^{\infty} F_n^{(k)} X^n$. -/
theorem one_sub_X_mul_mk_multistepFibPartialSum (k : ℕ) :
    (1 - (X : _root_.PowerSeries R)) *
        mk (fun n ↦ (PaperLib.Nat.multistepFibPartialSum k n : R)) =
      mk (fun n ↦ (PaperLib.Nat.multistepFib k n : R)) := by
  ext n
  cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_zero_X_mul, sub_zero, coeff_mk,
      PaperLib.Nat.multistepFibPartialSum_zero]
  | succ n =>
    rw [sub_mul, one_mul, map_sub, coeff_mk, coeff_succ_X_mul, coeff_mk, coeff_mk,
      PaperLib.Nat.multistepFibPartialSum_succ, _root_.Nat.cast_add, add_sub_cancel_left]

/-- Combined rational generating-function identity for the restricted partial sums over any ring
`R`: for every $k \ge 1$,
$\bigl(1 - \sum_{i=1}^{k} X^i\bigr)(1 - X) \sum_{n=0}^{\infty} f_k(n) X^n = X^{k - 1}$. -/
theorem one_sub_sum_mul_one_sub_X_mul_mk_multistepFibPartialSum {k : ℕ} (hk : 1 ≤ k) :
    (1 - ∑ i ∈ Finset.Icc 1 k, (X : _root_.PowerSeries R) ^ i) * (1 - X) *
        mk (fun n ↦ (PaperLib.Nat.multistepFibPartialSum k n : R)) =
      X ^ (k - 1) := by
  rw [mul_assoc, one_sub_X_mul_mk_multistepFibPartialSum, one_sub_sum_mul_mk_multistepFib hk]

/-- Sharpness of the hypothesis $1 \le k$ in `PaperLib.PowerSeries.one_sub_sum_mul_mk_multistepFib`:
over any nontrivial ring `R`, at $k = 0$ the left-hand side is $0$ whereas $X^{0 - 1} = 1$. -/
theorem one_sub_sum_mul_mk_multistepFib_zero_ne [Nontrivial R] :
    (1 - ∑ i ∈ Finset.Icc 1 0, (X : _root_.PowerSeries R) ^ i) *
        mk (fun n ↦ (PaperLib.Nat.multistepFib 0 n : R)) ≠
      X ^ (0 - 1) := by
  have hmk : mk (fun n ↦ (PaperLib.Nat.multistepFib 0 n : R)) = 0 := by
    ext n
    simp
  rw [hmk, mul_zero]
  exact zero_ne_one

end Ring

end PaperLib.PowerSeries
