module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Doubly Exponential Asymptotics of Polynomial Recurrences

Given an integer degree $d \ge 2$, nonnegative real coefficients $a : \mathrm{Fin}(d + 1) \to
\mathbb{R}$ with nonzero leading coefficient $a_d \ne 0$, and a sequence $A : \mathbb{N} \to
\mathbb{R}$ with $A_0 > 0$ satisfying the autonomous polynomial recurrence
$$A_n = \sum_{k=0}^{d} a_k A_{n-1}^k \qquad (n \ge 1),$$
dividing $A_n$ by $A_{n-1}^d$ and taking natural logarithms unrolls $\log A_n$ into an affine
combination of $\log a_d$ and $\log A_0$ plus a weighted sum of logarithmic perturbations with
exponentially decaying weights $d^{-1 - j}$. When $A$ is monotone and diverges to $+\infty$,
completing the finite sum to an infinite series yields explicit two-sided finite-$n$ bounds on
$\log A_n$ and $A_n$ together with the Aho–Sloane doubly exponential asymptotic equivalence
$$A_n \sim a_d^{-1 / (d - 1)} \exp\!\left(d^n \left(\frac{\log a_d}{d - 1} + \log A_0 +
  \sum_{j=0}^{\infty} d^{-1 - j} \log\!\left(1 + \sum_{k=0}^{d-1} \frac{a_k}{a_d}
    A_j^{k - d}\right)\right)\right).$$

## Main declarations

* `Asymptotics.polyRecurrence_pos`, `Asymptotics.polyRecurrence_ge_last_mul_pow`,
  `Asymptotics.polyRecurrence_le_sum_mul_pow`, `Asymptotics.polyRecurrence_step_ratio`,
  `Asymptotics.log_polyRecurrence_step`, `Asymptotics.polyRecurrence_monotone_of_le_one`,
  `Asymptotics.polyRecurrence_strictMono_of_lt_one`,
  `Asymptotics.polyRecurrence_ge_pow_mul_of_one_lt_mul_pow`,
  `Asymptotics.polyRecurrence_tendsto_atTop_of_one_lt_mul_pow`: global strict positivity, monomial
  bounds, normalized one-step ratio, one-step logarithmic recurrence, monotonicity propagation, and
  supercritical divergence criteria.
* `Asymptotics.log_polyRecurrence_eq`, `Asymptotics.log_polyRecurrence_eq_sum_logTerm`: exact
  finite-horizon logarithmic unrolling of $\log A_n$.
* `Asymptotics.polyRecurrenceLogTerm`, `Asymptotics.polyRecurrenceSeriesConst`,
  `Asymptotics.polyRecurrenceTail`: logarithmic perturbation summands, infinite series constant, and
  tail remainders, with `_def` and `@[simp, grind =]` base-case/pure-monomial evaluations.
* `Asymptotics.summable_polyRecurrenceLogTerm`, `Asymptotics.summable_polyRecurrenceLogTerm_add`,
  `Asymptotics.polyRecurrenceTail_succ`, `Asymptotics.sum_range_add_polyRecurrenceTail`,
  `Asymptotics.polyRecurrenceTail_nonneg`, `Asymptotics.polyRecurrenceTail_le`,
  `Asymptotics.tendsto_pow_mul_polyRecurrenceTail`: summability, shift decompositions, nonnegativity
  and geometric upper bounds on the tail remainder, and $o(1)$ decay of $d^n R_n$.
* `Asymptotics.log_polyRecurrence_eq_sub_tail`, `Asymptotics.polyRecurrence_log_bounds`,
  `Asymptotics.polyRecurrence_log_bounds_of_tail_le`,
  `Asymptotics.polyRecurrence_log_bounds_linear`, `Asymptotics.polyRecurrence_le_and_ge_exp`,
  `Asymptotics.polyRecurrence_isEquivalent`: two-sided logarithmic and multiplicative bounds and
  doubly exponential asymptotic equivalence.
* `Asymptotics.pure_dyadic_pow_log_eq`, `Asymptotics.pure_dyadic_pow_isEquivalent`,
  `Asymptotics.quadratic_plus_one_shifted_index_counterexample`,
  `Asymptotics.exists_polyRecurrence_shifted_index_counterexample`: concrete pure-power witness
  $A_n = 2^{2^n}$ and shifted-index sharpness counterexample $A_0 = 1$, $A_{n+1} = A_n^2 + 1$.
-/

open Filter Finset
open scoped Topology

namespace Asymptotics

/-! ### 1. Positivity, Monomial Bounds, Step Ratio, and Divergence Criteria -/

private lemma a_last_pos {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_top : a (Fin.last d) ≠ 0) : 0 < a (Fin.last d) :=
  lt_of_le_of_ne (ha_nonneg (Fin.last d)) ha_top.symm

private lemma perturbationSum_nonneg {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * x ^ ((k : ℤ) - d) :=
  sum_nonneg fun k _ ↦
    mul_nonneg (div_nonneg (ha_nonneg k.castSucc) (ha_nonneg (Fin.last d))) (zpow_nonneg hx _)

/-- For a polynomial recurrence $A_n = \sum_{k=0}^{d} a_k A_{n-1}^k$ with nonnegative coefficients,
nonzero leading coefficient $a_d \ne 0$, and $A_0 > 0$, every iterate satisfies $A_n > 0$. -/
public theorem polyRecurrence_pos {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ)) :
    ∀ n, 0 < A n := by
  have ha_pos := a_last_pos ha_nonneg ha_top
  intro n
  induction n with
  | zero => exact hA₀
  | succ m ih =>
    rw [hA_rec (m + 1) (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    have hlast : a (Fin.last d) * A m ^ d ≤ ∑ k : Fin (d + 1), a k * A m ^ (k : ℕ) := by
      have hle := single_le_sum (f := fun k : Fin (d + 1) ↦ a k * A m ^ (k : ℕ))
        (fun k _ ↦ mul_nonneg (ha_nonneg k) (pow_nonneg ih.le (k : ℕ))) (mem_univ (Fin.last d))
      rwa [Fin.val_last] at hle
    exact (mul_pos ha_pos (pow_pos ih d)).trans_le hlast

/-- Lower bound of $A_n$ by its top-degree monomial $a_d A_{n-1}^d$ for $n \ge 1$. -/
public theorem polyRecurrence_ge_last_mul_pow {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n : ℕ} (hn : 1 ≤ n) :
    a (Fin.last d) * A (n - 1) ^ d ≤ A n := by
  have hprev := (polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec (n - 1)).le
  rw [hA_rec n hn]
  have hle := single_le_sum (f := fun k : Fin (d + 1) ↦ a k * A (n - 1) ^ (k : ℕ))
    (fun k _ ↦ mul_nonneg (ha_nonneg k) (pow_nonneg hprev (k : ℕ))) (mem_univ (Fin.last d))
  rwa [Fin.val_last] at hle

/-- Upper bound $A_n \le (\sum_{k=0}^d a_k) A_{n-1}^d$ whenever $n \ge 1$ and $A_{n-1} \ge 1$. -/
public theorem polyRecurrence_le_sum_mul_pow {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ}
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n : ℕ} (hn : 1 ≤ n) (hA₁ : 1 ≤ A (n - 1)) :
    A n ≤ (∑ k : Fin (d + 1), a k) * A (n - 1) ^ d := by
  rw [hA_rec n hn, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ (Fin.is_le k)) (ha_nonneg k)

/-- **Normalized one-step ratio identity** for a degree-$d$ polynomial recurrence: for $n \ge 1$,
$$A_n / A_{n-1}^d = a_d \left(1 + \sum_{k=0}^{d-1} \frac{a_k}{a_d} A_{n-1}^{k - d}\right).$$ -/
public theorem polyRecurrence_step_ratio {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n : ℕ} (hn : 1 ≤ n) :
    A n / A (n - 1) ^ d =
      a (Fin.last d) *
        (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A (n - 1) ^ ((k : ℤ) - d)) := by
  have hx_ne : A (n - 1) ≠ 0 := (polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec (n - 1)).ne'
  have hxd_ne : A (n - 1) ^ d ≠ 0 := pow_ne_zero d hx_ne
  rw [hA_rec n hn, Fin.sum_univ_castSucc, Fin.val_last, add_div,
    mul_div_cancel_right₀ _ hxd_ne, div_eq_mul_inv, sum_mul, mul_add, mul_one, mul_sum, add_comm]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Fin.val_castSucc, zpow_sub₀ hx_ne, zpow_natCast, zpow_natCast, ← mul_assoc,
    mul_div_cancel₀ _ ha_top, div_eq_mul_inv, mul_assoc]

/-- **One-step logarithmic recurrence** for a degree-$d$ polynomial recurrence: for $n \ge 1$,
$$\log A_n = d \log A_{n-1} + \log a_d +
  \log\!\left(1 + \sum_{k=0}^{d-1} \frac{a_k}{a_d} A_{n-1}^{k - d}\right).$$ -/
public theorem log_polyRecurrence_step {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log (A n) =
      (d : ℝ) * Real.log (A (n - 1)) + Real.log (a (Fin.last d)) +
        Real.log (1 + ∑ k : Fin d,
          (a k.castSucc / a (Fin.last d)) * A (n - 1) ^ ((k : ℤ) - d)) := by
  have ha_pos := a_last_pos ha_nonneg ha_top
  have hAn := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n
  have hAn1 := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec (n - 1)
  have hpert : 0 < 1 + ∑ k : Fin d,
      (a k.castSucc / a (Fin.last d)) * A (n - 1) ^ ((k : ℤ) - d) :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (perturbationSum_nonneg ha_nonneg hAn1.le))
  have hlog := congrArg Real.log (polyRecurrence_step_ratio ha_nonneg ha_top hA₀ hA_rec hn)
  rw [Real.log_div hAn.ne' (pow_ne_zero d hAn1.ne'), Real.log_pow,
    Real.log_mul ha_pos.ne' hpert.ne'] at hlog
  linarith

/-- If $A_0 \le A_1$ and all coefficients $a_k$ are nonnegative with $a_d \ne 0$ and $A_0 > 0$,
then the polynomial recurrence sequence $A$ is monotone nondecreasing. -/
public theorem polyRecurrence_monotone_of_le_one {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (h01 : A 0 ≤ A 1) : Monotone A := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact h01
  | succ m ih =>
    have hAm := (polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec m).le
    rw [hA_rec (m + 1) (Nat.le_add_left 1 m), hA_rec (m + 1 + 1) (Nat.le_add_left 1 (m + 1)),
      Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAm ih _) (ha_nonneg k)

/-- If $d \ge 1$, $A_0 < A_1$, and all coefficients $a_k$ are nonnegative with $a_d \ne 0$ and
$A_0 > 0$, then the polynomial recurrence sequence $A$ is strictly increasing. -/
public theorem polyRecurrence_strictMono_of_lt_one {d : ℕ} (hd : 1 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (h01 : A 0 < A 1) : StrictMono A := by
  have ha_pos := a_last_pos ha_nonneg ha_top
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n with
  | zero => exact h01
  | succ m ih =>
    have hAm := (polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec m).le
    rw [hA_rec (m + 1) (Nat.le_add_left 1 m), hA_rec (m + 1 + 1) (Nat.le_add_left 1 (m + 1)),
      Nat.add_sub_cancel, Nat.add_sub_cancel, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.val_last]
    have hlow : ∑ k : Fin d, a k.castSucc * A m ^ (k.castSucc : ℕ) ≤
        ∑ k : Fin d, a k.castSucc * A (m + 1) ^ (k.castSucc : ℕ) :=
      sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hAm ih.le _) (ha_nonneg k.castSucc)
    have htop : a (Fin.last d) * A m ^ d < a (Fin.last d) * A (m + 1) ^ d :=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ih hAm (by omega)) ha_pos
    linarith

/-- Supercritical geometric lower bound: if $d \ge 2$ and $a_d A_{n_0}^{d - 1} > 1$, then
$A_{n_0 + m} \ge (a_d A_{n_0}^{d - 1})^m A_{n_0}$ for all $m \in \mathbb{N}$. -/
public theorem polyRecurrence_ge_pow_mul_of_one_lt_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ}
    (hA₀ : 0 < A 0) (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n₀ : ℕ} (hr : 1 < a (Fin.last d) * A n₀ ^ (d - 1)) (m : ℕ) :
    (a (Fin.last d) * A n₀ ^ (d - 1)) ^ m * A n₀ ≤ A (n₀ + m) := by
  have ha_pos := a_last_pos ha_nonneg ha_top
  have hAn₀ := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n₀
  induction m with
  | zero => simp
  | succ m ih =>
    have hrm : 1 ≤ (a (Fin.last d) * A n₀ ^ (d - 1)) ^ m := one_le_pow₀ hr.le
    have hge_n₀ : A n₀ ≤ A (n₀ + m) :=
      (le_mul_of_one_le_left hAn₀.le hrm).trans ih
    have hpow_ge : A n₀ ^ (d - 1) ≤ A (n₀ + m) ^ (d - 1) :=
      pow_le_pow_left₀ hAn₀.le hge_n₀ (d - 1)
    have hstep := polyRecurrence_ge_last_mul_pow ha_nonneg ha_top hA₀ hA_rec
      (n := n₀ + m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hstep
    have hd_split : A (n₀ + m) ^ d = A (n₀ + m) ^ (d - 1) * A (n₀ + m) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ d by omega), pow_succ]
    calc
      (a (Fin.last d) * A n₀ ^ (d - 1)) ^ (m + 1) * A n₀
          = (a (Fin.last d) * A n₀ ^ (d - 1)) *
              ((a (Fin.last d) * A n₀ ^ (d - 1)) ^ m * A n₀) := by ring
      _ ≤ (a (Fin.last d) * A (n₀ + m) ^ (d - 1)) * A (n₀ + m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge ha_pos.le) ih
              (mul_nonneg (pow_nonneg (by positivity) m) hAn₀.le)
              (mul_nonneg ha_pos.le (pow_nonneg (hAn₀.le.trans hge_n₀) _))
      _ = a (Fin.last d) * A (n₀ + m) ^ d := by rw [hd_split]; ring
      _ ≤ A (n₀ + (m + 1)) := by simpa only [Nat.add_assoc] using hstep

/-- Supercritical divergence criterion: if $d \ge 2$ and there exists $n_0 \in \mathbb{N}$ such
that $a_d A_{n_0}^{d - 1} > 1$, then $\lim_{n \to \infty} A_n = +\infty$. -/
public theorem polyRecurrence_tendsto_atTop_of_one_lt_mul_pow {d : ℕ} (hd : 2 ≤ d)
    {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0)
    {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    {n₀ : ℕ} (hr : 1 < a (Fin.last d) * A n₀ ^ (d - 1)) :
    Tendsto A atTop atTop := by
  have hAn₀ := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n₀
  have hgeom : Tendsto (fun m : ℕ ↦ (a (Fin.last d) * A n₀ ^ (d - 1)) ^ m * A n₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hAn₀
  rw [tendsto_atTop_atTop] at hgeom ⊢
  intro b
  obtain ⟨m₁, hm₁⟩ := hgeom b
  refine ⟨n₀ + m₁, fun n hn ↦ ?_⟩
  have hsub : m₁ ≤ n - n₀ := by omega
  have hle := polyRecurrence_ge_pow_mul_of_one_lt_mul_pow hd ha_nonneg ha_top hA₀ hA_rec hr
    (n - n₀)
  rw [Nat.add_sub_of_le (by omega : n₀ ≤ n)] at hle
  exact (hm₁ (n - n₀) hsub).trans hle

/-! ### 2. Exact Finite-Horizon Logarithmic Unrolling -/

/-- **Exact logarithmic unrolling identity** for a polynomial recurrence of degree $d \ge 2$:
for every $n \in \mathbb{N}$ (and in particular every $n \ge 1$),
$$\log A_n = \frac{d^n - 1}{d - 1} \log a_d + d^n \left(\log A_0 +
  \sum_{j=0}^{n-1} d^{-1 - j} \log\!\left(1 + \sum_{k=0}^{d-1} \frac{a_k}{a_d}
    A_j^{k - d}\right)\right).$$ -/
public theorem log_polyRecurrence_eq {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ)) (n : ℕ) :
    Real.log (A n) =
      (((d : ℝ) ^ n - 1) / ((d : ℝ) - 1)) * Real.log (a (Fin.last d)) +
        (d : ℝ) ^ n *
          (Real.log (A 0) +
            ∑ j ∈ Finset.range n,
              (d : ℝ) ^ (-1 - (j : ℤ)) *
                Real.log (1 + ∑ k : Fin d,
                  (a k.castSucc / a (Fin.last d)) * A j ^ ((k : ℤ) - d))) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep := log_polyRecurrence_step ha_nonneg ha_top hA₀ hA_rec (Nat.le_add_left 1 m)
    rw [Nat.add_sub_cancel] at hstep
    rw [hstep, ih, sum_range_succ]
    have hzpow : (d : ℝ) ^ (m + 1) * (d : ℝ) ^ (-1 - (m : ℤ)) = 1 := by
      rw [← zpow_natCast (d : ℝ) (m + 1), ← zpow_add₀ hd_ne]
      have hexp : ((m + 1 : ℕ) : ℤ) + (-1 - (m : ℤ)) = 0 := by omega
      rw [hexp, zpow_zero]
    set L := Real.log (1 + ∑ k : Fin d,
      (a k.castSucc / a (Fin.last d)) * A m ^ ((k : ℤ) - d))
    set S := ∑ j ∈ Finset.range m,
      (d : ℝ) ^ (-1 - (j : ℤ)) *
        Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A j ^ ((k : ℤ) - d))
    have hcoeff : (d : ℝ) * (((d : ℝ) ^ m - 1) / ((d : ℝ) - 1)) + 1 =
        ((d : ℝ) ^ (m + 1) - 1) / ((d : ℝ) - 1) := by
      field_simp [hd1_ne]
      ring
    calc
      (d : ℝ) * ((((d : ℝ) ^ m - 1) / ((d : ℝ) - 1)) * Real.log (a (Fin.last d)) +
          (d : ℝ) ^ m * (Real.log (A 0) + S)) + Real.log (a (Fin.last d)) + L
          = ((d : ℝ) * (((d : ℝ) ^ m - 1) / ((d : ℝ) - 1)) + 1) * Real.log (a (Fin.last d)) +
              (d : ℝ) ^ (m + 1) * (Real.log (A 0) + S) +
              ((d : ℝ) ^ (m + 1) * (d : ℝ) ^ (-1 - (m : ℤ))) * L := by
            rw [hzpow]; ring
      _ = (((d : ℝ) ^ (m + 1) - 1) / ((d : ℝ) - 1)) * Real.log (a (Fin.last d)) +
            (d : ℝ) ^ (m + 1) * (Real.log (A 0) + (S + (d : ℝ) ^ (-1 - (m : ℤ)) * L)) := by
            rw [hcoeff]; ring

/-! ### 3. Logarithmic Perturbation Series, Tail Remainder, and Asymptotic Equivalence -/

/-- The $j$-th logarithmic perturbation term
$d^{-1 - j} \log\bigl(1 + \sum_{k=0}^{d-1} (a_k / a_d) A_j^{k - d}\bigr)$
associated with a degree-$d$ polynomial recurrence. -/
noncomputable def polyRecurrenceLogTerm {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) (j : ℕ) : ℝ :=
  (d : ℝ) ^ (-1 - (j : ℤ)) *
    Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A j ^ ((k : ℤ) - d))

theorem polyRecurrenceLogTerm_def {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) (j : ℕ) :
    polyRecurrenceLogTerm a A j =
      (d : ℝ) ^ (-1 - (j : ℤ)) *
        Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A j ^ ((k : ℤ) - d)) := by
  rfl

/-- If all lower-degree coefficients $a_0, \dots, a_{d-1}$ vanish, every logarithmic perturbation
term `polyRecurrenceLogTerm a A j` is zero. -/
theorem polyRecurrenceLogTerm_eq_zero_of_castSucc_eq_zero {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha : ∀ k : Fin d, a k.castSucc = 0) (A : ℕ → ℝ) (j : ℕ) :
    polyRecurrenceLogTerm a A j = 0 := by
  simp [polyRecurrenceLogTerm_def, ha]

@[simp, grind =]
lemma polyRecurrenceLogTerm_snoc_zero {d : ℕ} (c : ℝ) (A : ℕ → ℝ) (j : ℕ) :
    polyRecurrenceLogTerm (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ) 0 c) A j = 0 :=
  polyRecurrenceLogTerm_eq_zero_of_castSucc_eq_zero (fun k ↦ by simp) A j

/-- The infinite logarithmic perturbation series constant
$K(a, A) = \sum_{j=0}^{\infty} \mathrm{polyRecurrenceLogTerm}(a, A, j)$ associated with a
degree-$d$ polynomial recurrence. -/
noncomputable def polyRecurrenceSeriesConst {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) : ℝ :=
  ∑' j : ℕ, polyRecurrenceLogTerm a A j

theorem polyRecurrenceSeriesConst_def {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) :
    polyRecurrenceSeriesConst a A = ∑' j : ℕ, polyRecurrenceLogTerm a A j := by
  rfl

/-- If all lower-degree coefficients vanish, `polyRecurrenceSeriesConst a A = 0`. -/
theorem polyRecurrenceSeriesConst_eq_zero_of_castSucc_eq_zero {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha : ∀ k : Fin d, a k.castSucc = 0) (A : ℕ → ℝ) :
    polyRecurrenceSeriesConst a A = 0 := by
  simp [polyRecurrenceSeriesConst_def, polyRecurrenceLogTerm_eq_zero_of_castSucc_eq_zero ha]

@[simp, grind =]
lemma polyRecurrenceSeriesConst_snoc_zero {d : ℕ} (c : ℝ) (A : ℕ → ℝ) :
    polyRecurrenceSeriesConst (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ) 0 c) A = 0 :=
  polyRecurrenceSeriesConst_eq_zero_of_castSucc_eq_zero (fun k ↦ by simp) A

/-- The tail remainder $R_n(a, A) = \sum_{j=0}^{\infty} \mathrm{polyRecurrenceLogTerm}(a, A, n + j)$
of the logarithmic perturbation series starting at index $n \in \mathbb{N}$. -/
noncomputable def polyRecurrenceTail {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, polyRecurrenceLogTerm a A (n + j)

theorem polyRecurrenceTail_def {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) (n : ℕ) :
    polyRecurrenceTail a A n = ∑' j : ℕ, polyRecurrenceLogTerm a A (n + j) := by
  rfl

@[simp, grind =]
lemma polyRecurrenceTail_zero {d : ℕ} (a : Fin (d + 1) → ℝ) (A : ℕ → ℝ) :
    polyRecurrenceTail a A 0 = polyRecurrenceSeriesConst a A := by
  simp [polyRecurrenceTail_def, polyRecurrenceSeriesConst_def]

/-- If all lower-degree coefficients vanish, `polyRecurrenceTail a A n = 0` for all $n$. -/
theorem polyRecurrenceTail_eq_zero_of_castSucc_eq_zero {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha : ∀ k : Fin d, a k.castSucc = 0) (A : ℕ → ℝ) (n : ℕ) :
    polyRecurrenceTail a A n = 0 := by
  simp [polyRecurrenceTail_def, polyRecurrenceLogTerm_eq_zero_of_castSucc_eq_zero ha]

@[simp, grind =]
lemma polyRecurrenceTail_snoc_zero {d : ℕ} (c : ℝ) (A : ℕ → ℝ) (n : ℕ) :
    polyRecurrenceTail (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ) 0 c) A n = 0 :=
  polyRecurrenceTail_eq_zero_of_castSucc_eq_zero (fun k ↦ by simp) A n

/-- Finite-horizon logarithmic unrolling written in terms of `polyRecurrenceLogTerm`. -/
theorem log_polyRecurrence_eq_sum_logTerm {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ)) (n : ℕ) :
    Real.log (A n) =
      (((d : ℝ) ^ n - 1) / ((d : ℝ) - 1)) * Real.log (a (Fin.last d)) +
        (d : ℝ) ^ n * (Real.log (A 0) + ∑ j ∈ Finset.range n, polyRecurrenceLogTerm a A j) :=
  log_polyRecurrence_eq hd ha_nonneg ha_top hA₀ hA_rec n

private lemma zpow_sub_nat_eq_inv_pow {x : ℝ} {d : ℕ} (k : Fin d) :
    x ^ ((k : ℤ) - d) = (x ^ (d - (k : ℕ)))⁻¹ := by
  have hk : ((k : ℤ) - d) = -((d - (k : ℕ) : ℕ) : ℤ) := by
    have hlt : (k : ℕ) < d := k.isLt
    omega
  rw [hk, zpow_neg, zpow_natCast]

private lemma perturbationLog_nonneg_and_anti {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 ≤ Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * y ^ ((k : ℤ) - d)) ∧
      Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * y ^ ((k : ℤ) - d)) ≤
        Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * x ^ ((k : ℤ) - d)) := by
  have hy : 0 < y := hx.trans_le hxy
  have hsum_y := perturbationSum_nonneg ha_nonneg hy.le
  have hsum_le : ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * y ^ ((k : ℤ) - d) ≤
      ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * x ^ ((k : ℤ) - d) := by
    refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
      (div_nonneg (ha_nonneg k.castSucc) (ha_nonneg (Fin.last d)))
    rw [zpow_sub_nat_eq_inv_pow, zpow_sub_nat_eq_inv_pow]
    exact inv_anti₀ (pow_pos hx _) (pow_le_pow_left₀ hx.le hxy _)
  exact ⟨Real.log_nonneg (by linarith),
    Real.log_le_log (by linarith) (by linarith)⟩

private lemma hasSum_zpow_neg_one_sub_add {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    HasSum (fun j : ℕ ↦ (d : ℝ) ^ (-1 - ((n + j : ℕ) : ℤ)))
      ((d : ℝ) ^ (-n : ℤ) / ((d : ℝ) - 1)) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hinv_lt : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hd_pos.le) hinv_lt).mul_left
    ((d : ℝ) ^ (-n : ℤ) * (d : ℝ)⁻¹)
  have hval : (d : ℝ) ^ (-n : ℤ) * (d : ℝ)⁻¹ * (1 - (d : ℝ)⁻¹)⁻¹ =
      (d : ℝ) ^ (-n : ℤ) / ((d : ℝ) - 1) := by
    have hsub : 1 - (d : ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
    field_simp [hd_ne, hd1_ne, hsub]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun j ↦ ?_
  rw [inv_pow, ← zpow_natCast (d : ℝ) j, ← zpow_neg, ← zpow_neg_one, ← zpow_add₀ hd_ne,
    ← zpow_add₀ hd_ne]
  congr 1
  push_cast
  ring

private lemma polyRecurrenceLogTerm_nonneg {d : ℕ} {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (j : ℕ) :
    0 ≤ polyRecurrenceLogTerm a A j := by
  rw [polyRecurrenceLogTerm_def]
  exact mul_nonneg (zpow_nonneg (Nat.cast_nonneg d) _)
    (Real.log_nonneg (le_add_of_nonneg_right (perturbationSum_nonneg ha_nonneg (hA j))))

/-- For a degree-$d \ge 2$ polynomial recurrence with nonnegative coefficients and a monotone
sequence $A$ satisfying $A_0 > 0$, the logarithmic perturbation series
`polyRecurrenceLogTerm a A` is summable. -/
theorem summable_polyRecurrenceLogTerm {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) :
    Summable (polyRecurrenceLogTerm a A) := by
  set M₀ := Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A 0 ^ ((k : ℤ) - d))
  have hgeom : Summable (fun j : ℕ ↦ (d : ℝ) ^ (-1 - (j : ℤ)) * M₀) := by
    simpa only [Nat.zero_add] using (hasSum_zpow_neg_one_sub_add hd 0).summable.mul_right M₀
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
  · exact polyRecurrenceLogTerm_nonneg ha_nonneg (fun m ↦ hA₀.le.trans (hmono (Nat.zero_le m))) j
  · rw [polyRecurrenceLogTerm_def]
    exact mul_le_mul_of_nonneg_left
      (perturbationLog_nonneg_and_anti ha_nonneg hA₀ (hmono (Nat.zero_le j))).2
      (zpow_nonneg (Nat.cast_nonneg d) _)

/-- Shifted summability of `j ↦ polyRecurrenceLogTerm a A (n + j)` for any starting index $n$. -/
theorem summable_polyRecurrenceLogTerm_add {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) (n : ℕ) :
    Summable (fun j : ℕ ↦ polyRecurrenceLogTerm a A (n + j)) :=
  (summable_polyRecurrenceLogTerm hd ha_nonneg hA₀ hmono).comp_injective (add_right_injective n)

/-- One-step decomposition `polyRecurrenceLogTerm a A n + polyRecurrenceTail a A (n + 1) =
polyRecurrenceTail a A n`. -/
theorem polyRecurrenceTail_succ {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) (n : ℕ) :
    polyRecurrenceLogTerm a A n + polyRecurrenceTail a A (n + 1) = polyRecurrenceTail a A n := by
  let g : ℕ → ℝ := fun j ↦ polyRecurrenceLogTerm a A (n + j)
  have hg : Summable (fun j : ℕ ↦ g (j + 1)) := by
    refine (summable_polyRecurrenceLogTerm_add hd ha_nonneg hA₀ hmono (n + 1)).congr fun j ↦ ?_
    exact congrArg (polyRecurrenceLogTerm a A) (by omega)
  have hzero := hg.hasSum.zero_add.tsum_eq
  rw [polyRecurrenceTail_def, polyRecurrenceTail_def]
  have hshift : (∑' j : ℕ, polyRecurrenceLogTerm a A (n + 1 + j)) = ∑' j : ℕ, g (j + 1) :=
    tsum_congr fun j ↦ congrArg (polyRecurrenceLogTerm a A) (by omega)
  rw [hshift]
  simpa only [g, Nat.add_zero] using hzero.symm

/-- Exact splitting of `polyRecurrenceSeriesConst` into its first $n$ terms plus
`polyRecurrenceTail a A n`. -/
theorem sum_range_add_polyRecurrenceTail {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) (n : ℕ) :
    (∑ j ∈ Finset.range n, polyRecurrenceLogTerm a A j) + polyRecurrenceTail a A n =
      polyRecurrenceSeriesConst a A := by
  have hs : Summable (fun j : ℕ ↦ polyRecurrenceLogTerm a A (j + n)) :=
    (summable_polyRecurrenceLogTerm_add hd ha_nonneg hA₀ hmono n).congr fun j ↦
      congrArg (polyRecurrenceLogTerm a A) (Nat.add_comm n j)
  have hshift : polyRecurrenceTail a A n = ∑' j : ℕ, polyRecurrenceLogTerm a A (j + n) :=
    tsum_congr fun j ↦ congrArg (polyRecurrenceLogTerm a A) (Nat.add_comm n j)
  rw [polyRecurrenceSeriesConst_def, hshift]
  exact hs.hasSum.sum_range_add.tsum_eq.symm

/-- Nonnegativity of the tail remainder `polyRecurrenceTail a A n` when $a_k \ge 0$ and $A_j \ge 0$
(in particular when $A_0 > 0$ and $A$ is monotone). -/
theorem polyRecurrenceTail_nonneg {d : ℕ} {a : Fin (d + 1) → ℝ} (ha_nonneg : ∀ i, 0 ≤ a i)
    {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) (n : ℕ) :
    0 ≤ polyRecurrenceTail a A n := by
  rw [polyRecurrenceTail_def]
  exact tsum_nonneg fun j ↦
    polyRecurrenceLogTerm_nonneg ha_nonneg (fun m ↦ hA₀.le.trans (hmono (Nat.zero_le m))) (n + j)

/-- **Geometric upper bound on the tail remainder**: for $d \ge 2$, $a_k \ge 0$, $A_0 > 0$, and
monotone $A$,
$$R_n(a, A) \le \frac{d^{-n}}{d - 1}
  \log\!\left(1 + \sum_{k=0}^{d-1} \frac{a_k}{a_d} A_n^{k - d}\right).$$ -/
theorem polyRecurrenceTail_le {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A) (n : ℕ) :
    polyRecurrenceTail a A n ≤
      ((d : ℝ) ^ (-n : ℤ) / ((d : ℝ) - 1)) *
        Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)) := by
  have hAn : 0 < A n := hA₀.trans_le (hmono (Nat.zero_le n))
  set Ln := Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d))
  have htail := (summable_polyRecurrenceLogTerm_add hd ha_nonneg hA₀ hmono n).hasSum
  have hgeom := (hasSum_zpow_neg_one_sub_add hd n).mul_right Ln
  rw [polyRecurrenceTail_def]
  refine hasSum_le (fun j ↦ ?_) htail hgeom
  rw [polyRecurrenceLogTerm_def]
  exact mul_le_mul_of_nonneg_left
    (perturbationLog_nonneg_and_anti ha_nonneg hAn (hmono (Nat.le_add_right n j))).2
    (zpow_nonneg (Nat.cast_nonneg d) _)

/-- If $d \ge 2$, $a_k \ge 0$, $A_0 > 0$, $A$ is monotone, and $\lim_{n \to \infty} A_n = +\infty$,
then the scaled tail $(d : \mathbb{R})^n \cdot \mathrm{polyRecurrenceTail}(a, A, n)$ converges to
$0$ as $n \to \infty$. -/
theorem tendsto_pow_mul_polyRecurrenceTail {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) {A : ℕ → ℝ} (hA₀ : 0 < A 0) (hmono : Monotone A)
    (htend : Tendsto A atTop atTop) :
    Tendsto (fun n ↦ (d : ℝ) ^ n * polyRecurrenceTail a A n) atTop (𝓝 0) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  have hterm_tendsto : ∀ k : Fin d,
      Tendsto (fun n ↦ (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)) atTop (𝓝 0) := by
    intro k
    have hdk : d - (k : ℕ) ≠ 0 := by have := k.isLt; omega
    have hpow : Tendsto (fun n ↦ (A n ^ (d - (k : ℕ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hdk).comp htend)
    simpa only [mul_zero, zpow_sub_nat_eq_inv_pow] using
      hpow.const_mul (a k.castSucc / a (Fin.last d))
  have hsum_tendsto : Tendsto
      (fun n ↦ ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d))
      atTop (𝓝 0) := by
    have hind : ∀ s : Finset (Fin d), Tendsto
        (fun n ↦ ∑ k ∈ s, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)) atTop (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [sum_empty] using tendsto_const_nhds
      | insert k s hks ih =>
        simpa only [sum_insert hks, add_zero] using (hterm_tendsto k).add ih
    exact hind Finset.univ
  have hupper_tendsto : Tendsto
      (fun n ↦ (1 / ((d : ℝ) - 1)) *
        Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hsum_tendsto
    rw [add_zero] at h1
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at hlog
    simpa only [mul_zero, Function.comp_apply] using hlog.const_mul (1 / ((d : ℝ) - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
    (fun n ↦ mul_nonneg (pow_nonneg (Nat.cast_nonneg d) n)
      (polyRecurrenceTail_nonneg ha_nonneg hA₀ hmono n))
    (fun n ↦ ?_)
  have hle := mul_le_mul_of_nonneg_left (polyRecurrenceTail_le hd ha_nonneg hA₀ hmono n)
    (pow_nonneg (Nat.cast_nonneg d) n)
  have hcancel : (d : ℝ) ^ n * ((d : ℝ) ^ (-n : ℤ) / ((d : ℝ) - 1)) = 1 / ((d : ℝ) - 1) := by
    rw [zpow_neg, zpow_natCast, mul_div_assoc', mul_inv_cancel₀ (pow_ne_zero n hd_ne)]
  rwa [← mul_assoc, hcancel] at hle

/-- Exact representation of $\log A_n$ in terms of `polyRecurrenceSeriesConst` and
`polyRecurrenceTail`. -/
theorem log_polyRecurrence_eq_sub_tail {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) (n : ℕ) :
    Real.log (A n) =
      (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
          polyRecurrenceSeriesConst a A) -
        Real.log (a (Fin.last d)) / ((d : ℝ) - 1) - (d : ℝ) ^ n * polyRecurrenceTail a A n := by
  have hsplit := sum_range_add_polyRecurrenceTail hd ha_nonneg hA₀ hmono n
  have hsum_eq : ∑ j ∈ Finset.range n, polyRecurrenceLogTerm a A j =
      polyRecurrenceSeriesConst a A - polyRecurrenceTail a A n := eq_sub_of_add_eq hsplit
  rw [log_polyRecurrence_eq_sum_logTerm hd ha_nonneg ha_top hA₀ hA_rec n, hsum_eq]
  ring

/-- **Exact upper and lower bounds on $\log A_n$** in terms of `polyRecurrenceSeriesConst` and
`polyRecurrenceTail`: for every $n \in \mathbb{N}$,
$$d^n C - \frac{\log a_d}{d - 1} - d^n R_n \le \log A_n \le d^n C - \frac{\log a_d}{d - 1},$$
where $C = \frac{\log a_d}{d - 1} + \log A_0 + K(a, A)$. -/
theorem polyRecurrence_log_bounds {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) (n : ℕ) :
    (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
          polyRecurrenceSeriesConst a A) -
        Real.log (a (Fin.last d)) / ((d : ℝ) - 1) -
        (d : ℝ) ^ n * polyRecurrenceTail a A n ≤ Real.log (A n) ∧
      Real.log (A n) ≤
        (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            polyRecurrenceSeriesConst a A) - Real.log (a (Fin.last d)) / ((d : ℝ) - 1) := by
  have heq := log_polyRecurrence_eq_sub_tail hd ha_nonneg ha_top hA₀ hA_rec hmono n
  have hnonneg : 0 ≤ (d : ℝ) ^ n * polyRecurrenceTail a A n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg d) n)
      (polyRecurrenceTail_nonneg ha_nonneg hA₀ hmono n)
  exact ⟨heq.symm.le, by linarith⟩

/-- Explicit tail-free logarithmic bounds on $\log A_n$ obtained by inserting
`polyRecurrenceTail_le`. -/
theorem polyRecurrence_log_bounds_of_tail_le {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) (n : ℕ) :
    (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
          polyRecurrenceSeriesConst a A) - Real.log (a (Fin.last d)) / ((d : ℝ) - 1) -
        (1 / ((d : ℝ) - 1)) *
          Real.log (1 + ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)) ≤
        Real.log (A n) ∧
      Real.log (A n) ≤
        (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            polyRecurrenceSeriesConst a A) - Real.log (a (Fin.last d)) / ((d : ℝ) - 1) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  obtain ⟨hlow, hhigh⟩ := polyRecurrence_log_bounds hd ha_nonneg ha_top hA₀ hA_rec hmono n
  have hle := mul_le_mul_of_nonneg_left (polyRecurrenceTail_le hd ha_nonneg hA₀ hmono n)
    (pow_nonneg (Nat.cast_nonneg d) n)
  have hcancel : (d : ℝ) ^ n * ((d : ℝ) ^ (-n : ℤ) / ((d : ℝ) - 1)) = 1 / ((d : ℝ) - 1) := by
    rw [zpow_neg, zpow_natCast, mul_div_assoc', mul_inv_cancel₀ (pow_ne_zero n hd_ne)]
  rw [← mul_assoc, hcancel] at hle
  exact ⟨by linarith, hhigh⟩

/-- Linearized perturbation sandwich for $\log A_n$ using $\log(1 + u) \le u$ on $[0, \infty)$. -/
theorem polyRecurrence_log_bounds_linear {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) (n : ℕ) :
    (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
          polyRecurrenceSeriesConst a A) - Real.log (a (Fin.last d)) / ((d : ℝ) - 1) -
        (1 / ((d : ℝ) - 1)) *
          ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d) ≤
        Real.log (A n) ∧
      Real.log (A n) ≤
        (d : ℝ) ^ n * (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            polyRecurrenceSeriesConst a A) - Real.log (a (Fin.last d)) / ((d : ℝ) - 1) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hAn := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n
  have hS := perturbationSum_nonneg ha_nonneg hAn.le
  obtain ⟨hlow, hhigh⟩ := polyRecurrence_log_bounds_of_tail_le hd ha_nonneg ha_top hA₀ hA_rec
    hmono n
  have hlog_le : Real.log (1 + ∑ k : Fin d,
      (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d)) ≤
      ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d) := by
    have h1pos : 0 < 1 + ∑ k : Fin d,
        (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d) := by linarith
    have h := Real.log_le_sub_one_of_pos h1pos
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (div_nonneg zero_le_one hd1_pos.le)
  exact ⟨by linarith, hhigh⟩

/-- Multiplicative two-sided bounds on $A_n$ when $A_n \ge 1$:
$$a_d^{-1/(d-1)} \exp(d^n C) \exp\!\left(-\frac{A_n^{-1}}{d - 1} \sum_{k=0}^{d-1}
  \frac{a_k}{a_d}\right) \le A_n \le a_d^{-1/(d-1)} \exp(d^n C).$$ -/
theorem polyRecurrence_le_and_ge_exp {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) {n : ℕ} (hAn₁ : 1 ≤ A n) :
    (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) *
        Real.exp ((d : ℝ) ^ n *
          (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            polyRecurrenceSeriesConst a A)) *
        Real.exp (-(A n)⁻¹ / ((d : ℝ) - 1) *
          ∑ k : Fin d, a k.castSucc / a (Fin.last d)) ≤ A n ∧
      A n ≤
        (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) *
          Real.exp ((d : ℝ) ^ n *
            (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
              polyRecurrenceSeriesConst a A)) := by
  have hd_cast : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have ha_pos := a_last_pos ha_nonneg ha_top
  have hAn : 0 < A n := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n
  obtain ⟨hlow, hhigh⟩ := polyRecurrence_log_bounds_linear hd ha_nonneg ha_top hA₀ hA_rec hmono n
  have hsum_inv : ∑ k : Fin d, (a k.castSucc / a (Fin.last d)) * A n ^ ((k : ℤ) - d) ≤
      (A n)⁻¹ * ∑ k : Fin d, a k.castSucc / a (Fin.last d) := by
    rw [mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [mul_comm (A n)⁻¹, zpow_sub_nat_eq_inv_pow]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (ha_nonneg k.castSucc) (ha_nonneg (Fin.last d)))
    have hdk : 1 ≤ d - (k : ℕ) := by have := k.isLt; omega
    have hp : A n ≤ A n ^ (d - (k : ℕ)) := by
      simpa only [pow_one] using pow_le_pow_right₀ hAn₁ hdk
    exact inv_anti₀ hAn hp
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_inv (div_nonneg zero_le_one hd1_pos.le)
  have hrpow : (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) =
      Real.exp (-(Real.log (a (Fin.last d)) / ((d : ℝ) - 1))) := by
    rw [Real.rpow_def_of_pos ha_pos]
    congr 1
    ring
  constructor
  · rw [hrpow, ← Real.exp_add, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hAn]
    refine Real.exp_le_exp.mpr ?_
    have hrew : -(A n)⁻¹ / ((d : ℝ) - 1) * ∑ k : Fin d, a k.castSucc / a (Fin.last d) =
        -((1 / ((d : ℝ) - 1)) * ((A n)⁻¹ * ∑ k : Fin d, a k.castSucc / a (Fin.last d))) := by ring
    linarith
  · rw [hrpow, ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hAn]
    refine Real.exp_le_exp.mpr ?_
    linarith

/-- **Doubly exponential asymptotic equivalence (Aho–Sloane law)** for a monotone, diverging
degree-$d \ge 2$ polynomial recurrence:
$$A_n \sim a_d^{-1 / (d - 1)} \exp\!\left(d^n \left(\frac{\log a_d}{d - 1} + \log A_0 +
  \sum_{j=0}^{\infty} \mathrm{polyRecurrenceLogTerm}(a, A, j)\right)\right)$$
as $n \to \infty$. -/
theorem polyRecurrence_isEquivalent {d : ℕ} (hd : 2 ≤ d) {a : Fin (d + 1) → ℝ}
    (ha_nonneg : ∀ i, 0 ≤ a i) (ha_top : a (Fin.last d) ≠ 0) {A : ℕ → ℝ} (hA₀ : 0 < A 0)
    (hA_rec : ∀ n, 1 ≤ n → A n = ∑ k : Fin (d + 1), a k * A (n - 1) ^ (k : ℕ))
    (hmono : Monotone A) (htend : Tendsto A atTop atTop) :
    A ~[atTop] (fun n ↦
      (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) *
        Real.exp ((d : ℝ) ^ n *
          (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            ∑' j : ℕ, polyRecurrenceLogTerm a A j))) := by
  have ha_pos := a_last_pos ha_nonneg ha_top
  have hrpow : (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) =
      Real.exp (-(Real.log (a (Fin.last d)) / ((d : ℝ) - 1))) := by
    rw [Real.rpow_def_of_pos ha_pos]
    congr 1
    ring
  refine isEquivalent_of_tendsto_one ?_
  have hratio : (A / fun n ↦
      (a (Fin.last d)) ^ (-((d : ℝ) - 1)⁻¹) *
        Real.exp ((d : ℝ) ^ n *
          (Real.log (a (Fin.last d)) / ((d : ℝ) - 1) + Real.log (A 0) +
            ∑' j : ℕ, polyRecurrenceLogTerm a A j))) =
      fun n ↦ Real.exp (-((d : ℝ) ^ n * polyRecurrenceTail a A n)) := by
    ext n
    simp only [Pi.div_apply]
    have hAn := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec n
    have hlog := log_polyRecurrence_eq_sub_tail hd ha_nonneg ha_top hA₀ hA_rec hmono n
    rw [polyRecurrenceSeriesConst_def] at hlog
    conv_lhs => rw [← Real.exp_log hAn, hrpow, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    rw [hlog]
    ring
  rw [hratio, ← Real.exp_zero]
  refine Real.continuous_exp.continuousAt.tendsto.comp ?_
  simpa only [neg_zero] using
    (tendsto_pow_mul_polyRecurrenceTail hd ha_nonneg hA₀ hmono htend).neg

/-! ### 4. Concrete Pure-Power Witness and Shifted-Index Sharpness Counterexample -/

private lemma pure_dyadic_coeffs_nonneg : ∀ i : Fin 3, 0 ≤ (![0, 0, 1] : Fin 3 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

private lemma pure_dyadic_rec : ∀ n : ℕ, 1 ≤ n →
    (2 : ℝ) ^ (2 ^ n) =
      ∑ k : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) k * ((2 : ℝ) ^ (2 ^ (n - 1))) ^ (k : ℕ) := by
  intro n hn
  rw [Fin.sum_univ_three]
  have h0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
  have h1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [h0, h1, h2, Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, zero_mul, one_mul, zero_add,
    zero_add, ← pow_mul]
  congr 1
  conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]

/-- **Concrete pure-power witness (`log_polyRecurrence_eq`)**: for $d = 2$, $a = (0, 0, 1)$, and
$A_n = 2^{2^n}$, `log_polyRecurrence_eq` holds and evaluates to $\log(2^{2^n}) = 2^n \log 2$. -/
theorem pure_dyadic_pow_log_eq (n : ℕ) :
    Real.log ((2 : ℝ) ^ (2 ^ n)) =
      (((2 : ℝ) ^ n - 1) / ((2 : ℝ) - 1)) *
          Real.log ((![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) +
        (2 : ℝ) ^ n *
          (Real.log ((2 : ℝ) ^ (2 ^ 0)) +
            ∑ j ∈ Finset.range n,
              (2 : ℝ) ^ (-1 - (j : ℤ)) *
                Real.log (1 + ∑ k : Fin 2,
                  ((![0, 0, 1] : Fin 3 → ℝ) k.castSucc /
                    (![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
                    ((2 : ℝ) ^ (2 ^ j)) ^ ((k : ℤ) - 2))) ∧
      Real.log ((2 : ℝ) ^ (2 ^ n)) = (2 : ℝ) ^ n * Real.log 2 := by
  have htop : (![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by norm_num [Fin.last]
  have h0 : 0 < (2 : ℝ) ^ (2 ^ 0) := by norm_num
  refine ⟨log_polyRecurrence_eq (d := 2) le_rfl pure_dyadic_coeffs_nonneg htop h0
    pure_dyadic_rec n, ?_⟩
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- **Concrete pure-power witness (`polyRecurrence_isEquivalent`)**: for $d = 2$, $a = (0, 0, 1)$,
and $A_n = 2^{2^n}$, `polyRecurrence_isEquivalent` holds and its asymptotic right-hand side equals
$\exp(2^n \log 2)$ for every $n$. -/
theorem pure_dyadic_pow_isEquivalent :
    (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n)) ~[atTop]
      (fun n : ℕ ↦
        ((![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
          Real.exp ((2 : ℝ) ^ n *
            (Real.log ((![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) +
              Real.log ((2 : ℝ) ^ (2 ^ 0)) +
              ∑' j : ℕ,
                polyRecurrenceLogTerm (![0, 0, 1] : Fin 3 → ℝ)
                  (fun m ↦ (2 : ℝ) ^ (2 ^ m)) j))) ∧
      ∀ n : ℕ,
        ((![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
          Real.exp ((2 : ℝ) ^ n *
            (Real.log ((![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) +
              Real.log ((2 : ℝ) ^ (2 ^ 0)) +
              ∑' j : ℕ,
                polyRecurrenceLogTerm (![0, 0, 1] : Fin 3 → ℝ)
                  (fun m ↦ (2 : ℝ) ^ (2 ^ m)) j)) =
          Real.exp ((2 : ℝ) ^ n * Real.log 2) := by
  have htop : (![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by norm_num [Fin.last]
  have h0 : 0 < (2 : ℝ) ^ (2 ^ 0) := by norm_num
  have hmono : Monotone (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n)) :=
    polyRecurrence_monotone_of_le_one pure_dyadic_coeffs_nonneg htop h0 pure_dyadic_rec
      (by norm_num)
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 ^ n)) atTop atTop :=
    polyRecurrence_tendsto_atTop_of_one_lt_mul_pow (d := 2) le_rfl pure_dyadic_coeffs_nonneg htop
      h0 pure_dyadic_rec (n₀ := 0) (by norm_num [Fin.last])
  refine ⟨polyRecurrence_isEquivalent (d := 2) le_rfl pure_dyadic_coeffs_nonneg htop h0
    pure_dyadic_rec hmono htend, fun n ↦ ?_⟩
  have hcast : ∀ k : Fin 2, (![0, 0, 1] : Fin 3 → ℝ) k.castSucc = 0 := by
    intro k; fin_cases k <;> rfl
  have htsum : (∑' j : ℕ,
      polyRecurrenceLogTerm (![0, 0, 1] : Fin 3 → ℝ) (fun m ↦ (2 : ℝ) ^ (2 ^ m)) j) = 0 := by
    rw [← polyRecurrenceSeriesConst_def]
    exact polyRecurrenceSeriesConst_eq_zero_of_castSucc_eq_zero hcast _
  have hlast : (![0, 0, 1] : Fin 3 → ℝ) (Fin.last 2) = 1 := rfl
  rw [htsum, hlast, Real.one_rpow, Real.log_one, zero_div, zero_add, add_zero, one_mul, pow_zero,
    pow_one]

/-- **Shifted-index sharpness counterexample**: for $d = 2$, $a = (1, 0, 1)$, and any sequence
$A : \mathbb{N} \to \mathbb{R}$ satisfying $A_0 = 1$ and $A_{n+1} = A_n^2 + 1$:
1. $A$ satisfies the degree-$2$ polynomial recurrence with coefficients $a = (1, 0, 1)$, is
   monotone, and diverges to $+\infty$;
2. if $A_j$ inside $\sum_{j=0}^{\infty}$ in `polyRecurrence_isEquivalent` is erroneously replaced
   by $A_{n-1}$, the resulting expression converges to $1$ as $n \to \infty$ and is therefore
   **not** asymptotically equivalent to $A$. -/
theorem quadratic_plus_one_shifted_index_counterexample {A : ℕ → ℝ} (hA₀_eq : A 0 = 1)
    (hA_succ : ∀ n, A (n + 1) = A n ^ 2 + 1) :
    (∀ n, 1 ≤ n → A n = ∑ k : Fin 3, (![1, 0, 1] : Fin 3 → ℝ) k * A (n - 1) ^ (k : ℕ)) ∧
    Monotone A ∧ Tendsto A atTop atTop ∧
    Tendsto (fun n : ℕ ↦ ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
        Real.exp ((2 : ℝ) ^ n *
          (Real.log ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) + Real.log (A 0) +
            ∑' j : ℕ, (2 : ℝ) ^ (-1 - (j : ℤ)) * Real.log (1 + ∑ k : Fin 2,
              ((![1, 0, 1] : Fin 3 → ℝ) k.castSucc / (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
                A (n - 1) ^ ((k : ℤ) - 2))))) atTop (𝓝 1) ∧
    ¬ (A ~[atTop] fun n : ℕ ↦ ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
        Real.exp ((2 : ℝ) ^ n *
          (Real.log ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) + Real.log (A 0) +
            ∑' j : ℕ, (2 : ℝ) ^ (-1 - (j : ℤ)) * Real.log (1 + ∑ k : Fin 2,
              ((![1, 0, 1] : Fin 3 → ℝ) k.castSucc / (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
                A (n - 1) ^ ((k : ℤ) - 2))))) := by
  have ha_nonneg : ∀ i : Fin 3, 0 ≤ (![1, 0, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have ha_top : (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by norm_num [Fin.last]
  have hA₀ : 0 < A 0 := by linarith
  have hA_rec : ∀ n, 1 ≤ n →
      A n = ∑ k : Fin 3, (![1, 0, 1] : Fin 3 → ℝ) k * A (n - 1) ^ (k : ℕ) := by
    intro n hn
    conv_lhs => rw [← Nat.sub_add_cancel hn, hA_succ]
    rw [Fin.sum_univ_three]
    have c0 : (![1, 0, 1] : Fin 3 → ℝ) 0 = 1 := rfl
    have c1 : (![1, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have c2 : (![1, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [c0, c1, c2, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  have hA₁ : A 1 = 2 := by rw [hA_succ 0, hA₀_eq]; norm_num
  have hmono : Monotone A :=
    polyRecurrence_monotone_of_le_one ha_nonneg ha_top hA₀ hA_rec (by linarith)
  have htend : Tendsto A atTop atTop :=
    polyRecurrence_tendsto_atTop_of_one_lt_mul_pow (d := 2) le_rfl ha_nonneg ha_top hA₀ hA_rec
      (n₀ := 1) (by rw [hA₁]; norm_num [Fin.last])
  have hpow_le : ∀ m : ℕ, (2 : ℝ) ^ m ≤ A m := by
    intro m
    induction m with
    | zero => simp [hA₀_eq]
    | succ m ih =>
      rcases m with _ | m
      · norm_num [hA₁]
      · rw [hA_succ (m + 1)]
        have hsq : ((2 : ℝ) ^ (m + 1)) ^ 2 ≤ A (m + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih 2
        have hexp : (2 : ℝ) ^ (m + 2) ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
  have htsum_two : (∑' j : ℕ, (2 : ℝ) ^ (-1 - (j : ℤ))) = 1 := by
    have hg := (hasSum_zpow_neg_one_sub_add (d := 2) le_rfl 0).tsum_eq
    simp only [Nat.zero_add, Nat.cast_ofNat] at hg
    rw [hg]
    norm_num
  set B : ℕ → ℝ := fun n ↦ ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
    Real.exp ((2 : ℝ) ^ n *
      (Real.log ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) + Real.log (A 0) +
        ∑' j : ℕ, (2 : ℝ) ^ (-1 - (j : ℤ)) * Real.log (1 + ∑ k : Fin 2,
          ((![1, 0, 1] : Fin 3 → ℝ) k.castSucc / (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
            A (n - 1) ^ ((k : ℤ) - 2))))
  have hB_simp : ∀ n : ℕ, B n = Real.exp ((2 : ℝ) ^ n * Real.log (1 + (A (n - 1) ^ 2)⁻¹)) := by
    intro n
    have hlast : (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2) = 1 := rfl
    have hfin : ∑ k : Fin 2,
        ((![1, 0, 1] : Fin 3 → ℝ) k.castSucc / (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
          A (n - 1) ^ ((k : ℤ) - 2) = (A (n - 1) ^ 2)⁻¹ := by
      rw [Fin.sum_univ_two, hlast]
      have h0_cast : (![1, 0, 1] : Fin 3 → ℝ) (0 : Fin 2).castSucc = 1 := rfl
      have h1_cast : (![1, 0, 1] : Fin 3 → ℝ) (1 : Fin 2).castSucc = 0 := rfl
      rw [h0_cast, h1_cast, Fin.val_zero, Fin.val_one]
      have hz : ((0 : ℕ) : ℤ) - 2 = -(2 : ℤ) := by omega
      rw [hz, zpow_neg, zpow_ofNat]
      ring
    dsimp only [B]
    rw [hfin, hlast, hA₀_eq, Real.one_rpow, Real.log_one, zero_div, zero_add, zero_add, one_mul,
      tsum_mul_right, htsum_two, one_mul]
  have hexp_tendsto :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.log (1 + (A (n - 1) ^ 2)⁻¹)) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n : ℕ ↦ (4 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).const_mul (4 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf
      (Eventually.of_forall fun n ↦ ?_) ?_
    · have hAp := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec (n - 1)
      exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hAp := polyRecurrence_pos ha_nonneg ha_top hA₀ hA_rec (n - 1)
      have hlog_le : Real.log (1 + (A (n - 1) ^ 2)⁻¹) ≤ (A (n - 1) ^ 2)⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (A (n - 1) ^ 2)⁻¹)
        linarith
      have hAn1_sq : ((2 : ℝ) ^ (n - 1)) ^ 2 ≤ A (n - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hpow_le (n - 1)) 2
      have hinv_le : (A (n - 1) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ (n - 1)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hAn1_sq
      have hprod_eq : (2 : ℝ) ^ n * (((2 : ℝ) ^ (n - 1)) ^ 2)⁻¹ = (4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [Nat.add_sub_cancel, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
        have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        rw [pow_succ]
        field_simp [h2m]
        ring
      exact (mul_le_mul_of_nonneg_left (hlog_le.trans hinv_le) (by positivity)).trans_eq hprod_eq
  have hB_tendsto : Tendsto B atTop (𝓝 1) := by
    have hB_eq : B = fun n ↦ Real.exp ((2 : ℝ) ^ n * Real.log (1 + (A (n - 1) ^ 2)⁻¹)) :=
      funext hB_simp
    rw [hB_eq]
    simpa only [Real.exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp hexp_tendsto
  have hnot_equiv : ¬ (A ~[atTop] B) := by
    intro heq
    exact not_tendsto_nhds_of_tendsto_atTop (heq.tendsto_atTop htend) 1 hB_tendsto
  exact ⟨hA_rec, hmono, htend, hB_tendsto, hnot_equiv⟩

/-- Unconditional inhabitation witness for `quadratic_plus_one_shifted_index_counterexample`:
there exists a sequence $A : \mathbb{N} \to \mathbb{R}$ with $A_0 = 1$ and $A_{n+1} = A_n^2 + 1$
satisfying all standing hypotheses of a monotone, diverging degree-$2$ polynomial recurrence with
$a = (1, 0, 1)$, for which the frozen-index candidate converges to $1$ and fails asymptotic
equivalence. -/
theorem exists_polyRecurrence_shifted_index_counterexample :
    ∃ A : ℕ → ℝ, A 0 = 1 ∧ (∀ n, A (n + 1) = A n ^ 2 + 1) ∧
      Monotone A ∧ Tendsto A atTop atTop ∧
      ¬ (A ~[atTop] fun n : ℕ ↦ ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) ^ (-((2 : ℝ) - 1)⁻¹) *
        Real.exp ((2 : ℝ) ^ n *
          (Real.log ((![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) / ((2 : ℝ) - 1) + Real.log (A 0) +
            ∑' j : ℕ, (2 : ℝ) ^ (-1 - (j : ℤ)) * Real.log (1 + ∑ k : Fin 2,
              ((![1, 0, 1] : Fin 3 → ℝ) k.castSucc / (![1, 0, 1] : Fin 3 → ℝ) (Fin.last 2)) *
                A (n - 1) ^ ((k : ℤ) - 2))))) := by
  let A : ℕ → ℝ := fun n ↦ Nat.rec 1 (fun _ x ↦ x ^ 2 + 1) n
  obtain ⟨_, hmono, htend, _, hnot⟩ :=
    quadratic_plus_one_shifted_index_counterexample (A := A) rfl (fun _ ↦ rfl)
  exact ⟨A, rfl, fun _ ↦ rfl, hmono, htend, hnot⟩

end Asymptotics
