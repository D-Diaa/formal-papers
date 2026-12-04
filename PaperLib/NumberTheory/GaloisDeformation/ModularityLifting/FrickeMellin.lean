/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Hasse–Weil Euler Recurrences and Fricke–Mellin Functional Equations

This module establishes, under standard Lean axioms, arithmetic prime-power divisor bounds for
Hasse–Weil Euler recurrences, absolute convergence of the associated Dirichlet $L$-series on
$\mathrm{Re}(s) > 3/2$, and arbitrary-real-weight Fricke–Atkin–Lehner Mellin continuation,
split-integral formula, functional equation, central vanishing, and explicit positive/negative
root-number realizations:

1. **Hasse–Chebyshev prime-power bounds and Dirichlet $L$-series convergence**:
   good-prime quadratic recurrences $f(e + 2) = f(1) f(e + 1) - q f(e)$ under $|f(1)| \le 2\sqrt{q}$
   satisfy $|f(e)| \le (e + 1) q^{e/2} = \sigma_0(q^e)\sqrt{q^e}$; bad-prime multiplicative
   recurrences $f(e + 1) = f(1) f(e)$ under $|f(1)| \le 1$ satisfy $|f(e)| \le 1 \le
   \sigma_0(q^e)\sqrt{q^e}$; multiplicative globalization yields $|a(n)| \le \sigma_0(n)\sqrt{n}$
   for all $n \ne 0$, implying absolute convergence of $\sum_{n=1}^\infty a(n) n^{-s}$ on
   $\mathrm{Re}(s) > 3/2$.
2. **Fricke–Atkin–Lehner cusp kernels (`PaperLib.MeasureTheory.IsFrickeKernel`)**:
   for arbitrary real weight $k \in \mathbb{R}$ and root number $w \in \mathbb{C}$ ($w^2 = 1$),
   characterizes continuous kernels $g : \mathbb{R} \to \mathbb{C}$ on $(0, \infty)$ with
   exponential tail decay at $+\infty$ and Fricke inversion symmetry $g(y^{-1}) = w\,y^k\,g(y)$,
   bridging to `WeakFEPair` and `IsStrongFEPair` when $k > 0$.
3. **Entire Mellin continuation, split-integral representation, functional equation, and explicit
   root-number realizations**:
   proves rapid origin decay $g(y) = O(y^{-b})$ as $y \to 0^+$ for all $b \in \mathbb{R}$, global
   `MellinConvergent g s` and entire holomorphy `Differentiable ℂ (mellin g)`, the symmetric
   $(1, \infty)$ integral representation
   $\Lambda(g, s) = \int_1^\infty g(y)(y^{s-1} + w\,y^{k-1-s})\,dy$, the functional equation
   $\Lambda(g, k - s) = w\,\Lambda(g, s)$, forced central vanishing $\Lambda(g, k/2) = 0$ when
   $w = -1$, and explicit nonzero kernels `PaperLib.MeasureTheory.frickePlusKernel` ($w = +1$,
   $\Lambda(h_+, k/2) \ne 0$) and `PaperLib.MeasureTheory.frickeMinusKernel` ($w = -1$,
   $\Lambda(h_-, k/2) = 0$) for every $k \in \mathbb{R}$.

## Main definitions

* `PaperLib.MeasureTheory.IsFrickeKernel`: typeclass characterizing weight-$k$ Fricke cusp kernels
  with root number $w \in \mathbb{C}$ ($w^2 = 1$).
* `PaperLib.MeasureTheory.IsFrickeKernel.toWeakFEPair`: canonical self-dual `WeakFEPair ℂ` attached
  to a positive-weight Fricke kernel.
* `PaperLib.MeasureTheory.frickePlusKernel`, `PaperLib.MeasureTheory.frickeMinusKernel`: explicit
  nonzero weight-$k$ Fricke cusp kernels with root numbers $w = +1$ and $w = -1$.

## Main results

* `PaperLib.ArithmeticFunction.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence`,
  `PaperLib.ArithmeticFunction.IsMultiplicative.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence`:
  global divisor-times-square-root bound $|a(n)| \le \sigma_0(n)\sqrt{n}$ from local good-prime
  quadratic and bad-prime multiplicative Euler recurrences.
* `PaperLib.LSeries.lSeriesSummable_of_abs_le_sigma_zero_mul_sqrt`,
  `PaperLib.LSeries.lSeriesSummable_of_euler_recurrence`: absolute convergence of Dirichlet
  $L$-series on $\mathrm{Re}(s) > 3/2$.
* `PaperLib.MeasureTheory.IsFrickeKernel.mellinConvergent`,
  `PaperLib.MeasureTheory.IsFrickeKernel.differentiable_mellin`: global convergence and entire
  analytic continuation of the Mellin transform $\Lambda(g, s)$ for arbitrary real weight $k$.
* `PaperLib.MeasureTheory.IsFrickeKernel.mellin_eq_integral_Ioi_one`,
  `PaperLib.MeasureTheory.IsFrickeKernel.mellin_sub`,
  `PaperLib.MeasureTheory.IsFrickeKernel.mellin_div_two_eq_zero`: symmetric $(1, \infty)$
  split-integral formula, Fricke–Mellin functional equation $\Lambda(g, k - s) = w\,\Lambda(g, s)$,
  and forced central vanishing at $s = k/2$ when $w = -1$.
* `PaperLib.MeasureTheory.mellin_frickePlusKernel_div_two_ne_zero`,
  `PaperLib.MeasureTheory.mellin_frickeMinusKernel_div_two_eq_zero`: nonvanishing vs. forced
  vanishing of the central Mellin value for opposite root numbers.

## References

* G. Cornell, J. H. Silverman, and G. Stevens (eds.), *Modular Forms and Fermat's Last Theorem*,
  Springer, 1997. DOI: `10.1007/978-1-4612-1974-3`, ISBN `9780387989983`.
* H. Hida, *Modular Forms and Galois Cohomology*, Cambridge University Press, 2000.
  DOI: `10.1017/cbo9780511526046`, ISBN `9780521770361`.
* A. Wiles, *On ordinary $\lambda$-adic representations associated to modular forms*,
  Invent. Math. 94 (1988), 529–573. DOI: `10.1007/bf01394275`.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*,
  Ann. of Math. (2) 141 (1995), 443–551. DOI: `10.2307/2118559`.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. (2) 141 (1995), 553–572. DOI: `10.2307/2118560`.

## Tags

Hasse–Weil L-series, Euler recurrence, Mellin transform, Fricke involution, functional equation,
root number
-/

public section

namespace PaperLib

open Set Filter Asymptotics Topology
open scoped LSeries.notation

/-! ### Hasse–Chebyshev Prime-Power Bounds and Dirichlet $L$-Series Convergence -/

namespace ArithmeticFunction

open _root_.ArithmeticFunction

section HasseEulerBounds

/-- Good-prime quadratic recurrence bound: if $f : \mathbb{N} \to \mathbb{Z}$ satisfies $f(0) = 1$,
$f(e + 2) = f(1) f(e + 1) - q f(e)$ for all $e \in \mathbb{N}$, and $|f(1)| \le 2\sqrt{q}$, then
$|f(e)| \le (e + 1) q^{e/2}$ for every $e \in \mathbb{N}$. -/
theorem abs_le_mul_rpow_of_quadratic_recurrence {q : ℕ} {f : ℕ → ℤ}
    (hf0 : f 0 = 1)
    (hrec : ∀ e : ℕ, f (e + 2) = f 1 * f (e + 1) - (q : ℤ) * f e)
    (hhasse : |(f 1 : ℝ)| ≤ 2 * Real.sqrt q) (e : ℕ) :
    |(f e : ℝ)| ≤ ((e + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((e : ℝ) / 2) := by
  -- Step 1: Construct conjugate characteristic roots α, β with ‖α‖ = ‖β‖ = √q.
  have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hsq : (f 1 : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    have h1 : |(f 1 : ℝ)| ≤ |2 * Real.sqrt q| := by
      rwa [abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt q)]
    have h2 := sq_le_sq.mpr h1
    rwa [mul_pow, Real.sq_sqrt hq_nonneg, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
  set Δ : ℝ := 4 * (q : ℝ) - (f 1 : ℝ) ^ 2
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hsq
  let α : ℂ := ((f 1 : ℂ) + Complex.I * (Real.sqrt Δ : ℂ)) / 2
  let β : ℂ := ((f 1 : ℂ) - Complex.I * (Real.sqrt Δ : ℂ)) / 2
  have hadd : α + β = (f 1 : ℂ) := by dsimp [α, β]; ring
  have hmul : α * β = (q : ℂ) := by
    dsimp [α, β]
    calc
      (((f 1 : ℂ) + Complex.I * ↑(Real.sqrt Δ)) / 2) *
          (((f 1 : ℂ) - Complex.I * ↑(Real.sqrt Δ)) / 2)
        = ((f 1 : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sqrt Δ : ℂ) ^ 2) / 4 := by ring
      _ = (((f 1 : ℝ) ^ 2 + Real.sqrt Δ ^ 2 : ℝ) : ℂ) / 4 := by
        rw [Complex.I_sq]; push_cast; ring
      _ = (q : ℂ) := by
        rw [Real.sq_sqrt hΔ]; dsimp [Δ]; push_cast; ring
  have hnorm_α : ‖α‖ = Real.sqrt q := by
    have hns : Complex.normSq α = q := by
      dsimp [α]
      rw [Complex.normSq_apply]
      have hre : (((f 1 : ℂ) + Complex.I * ↑(Real.sqrt Δ)) / 2).re = (f 1 : ℝ) / 2 := by
        simp [add_div]
      have him : (((f 1 : ℂ) + Complex.I * ↑(Real.sqrt Δ)) / 2).im = Real.sqrt Δ / 2 := by
        simp [add_div]
      rw [hre, him]
      calc
        (f 1 : ℝ) / 2 * ((f 1 : ℝ) / 2) + Real.sqrt Δ / 2 * (Real.sqrt Δ / 2)
          = ((f 1 : ℝ) ^ 2 + Real.sqrt Δ ^ 2) / 4 := by ring
        _ = q := by rw [Real.sq_sqrt hΔ]; dsimp [Δ]; ring
    rw [Complex.norm_def, hns]
  have hnorm_β : ‖β‖ = Real.sqrt q := by
    have hconj : β = starRingEnd ℂ α := by
      dsimp [α, β]
      simp only [map_div₀, map_add, map_intCast, map_mul, Complex.conj_I, Complex.conj_ofReal,
        map_ofNat]
      ring
    rw [hconj, RCLike.norm_conj, hnorm_α]
  -- Step 2: Express f(n) as the symmetric power sum ∑_{j=0}^n α^j β^{n-j} by two-step induction.
  let S : ℕ → ℂ := fun n ↦ ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j)
  have hfeq : ∀ n : ℕ, (f n : ℂ) = S n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [S, hf0]
    | one => simp [S, Finset.sum_range_succ, ← hadd, add_comm]
    | more m ih0 ih1 =>
      have hrec_c : (f (m + 2) : ℂ) = (f 1 : ℂ) * (f (m + 1) : ℂ) - (q : ℂ) * (f m : ℂ) := by
        exact_mod_cast hrec m
      rw [hrec_c, ih0, ih1, ← hadd, ← hmul]
      dsimp [S]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hs1 : ∑ i ∈ Finset.range (m + 2), α * (α ^ i * β ^ (m + 1 - i)) =
          (∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i)) + α ^ (m + 2) := by
        rw [Finset.sum_range_succ]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ← pow_succ']
        · simp [pow_succ']
      have hs2 : ∑ i ∈ Finset.range (m + 2), β * (α ^ i * β ^ (m + 1 - i)) =
          ∑ i ∈ Finset.range (m + 2), α ^ i * β ^ (m + 2 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : m + 2 - i = (m + 1 - i) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have hs3 : ∑ i ∈ Finset.range (m + 1), α * β * (α ^ i * β ^ (m - i)) =
          ∑ i ∈ Finset.range (m + 1), α ^ (i + 1) * β ^ (m + 1 - i) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]
        ring
      rw [hs1, hs2, hs3, Finset.sum_range_succ _ (m + 2)]
      simp only [Nat.sub_self, pow_zero, mul_one]
      ring
  -- Step 3: Bound |f(e)| via the triangle inequality and ‖α‖ = ‖β‖ = √q.
  have hnorm_f : |(f e : ℝ)| = ‖(f e : ℂ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_intCast]
  rw [hnorm_f, hfeq e]
  calc
    ‖S e‖ ≤ ∑ j ∈ Finset.range (e + 1), ‖α ^ j * β ^ (e - j)‖ := norm_sum_le _ _
    _ = ∑ _ ∈ Finset.range (e + 1), Real.sqrt q ^ e := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hje : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, norm_pow, hnorm_α, hnorm_β, ← pow_add, Nat.add_sub_of_le hje]
    _ = ((e + 1 : ℕ) : ℝ) * Real.sqrt q ^ e := by simp
    _ = ((e + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((e : ℝ) / 2) := by
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg]; ring_nf

/-- For any prime $q$ and exponent $e \in \mathbb{N}$, $(e + 1) q^{e/2} = \sigma_0(q^e)\sqrt{q^e}$.
-/
theorem mul_rpow_half_eq_sigma_zero_mul_sqrt {q : ℕ} (hq : q.Prime) (e : ℕ) :
    ((e + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((e : ℝ) / 2) =
      (sigma 0 (q ^ e) : ℝ) * Real.sqrt ((q ^ e : ℕ) : ℝ) := by
  have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [sigma_zero_apply_prime_pow hq]
  congr 1
  rw [Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) e, ← Real.rpow_mul hq_nonneg]
  ring_nf

/-- For any prime $q$, a sequence $f : \mathbb{N} \to \mathbb{Z}$ satisfying $f(0) = 1$,
$f(e + 2) = f(1) f(e + 1) - q f(e)$, and $|f(1)| \le 2\sqrt{q}$ obeys
$|f(e)| \le \sigma_0(q^e)\sqrt{q^e}$ for all $e \in \mathbb{N}$. -/
theorem abs_le_sigma_zero_mul_sqrt_of_quadratic_recurrence {q : ℕ} (hq : q.Prime) {f : ℕ → ℤ}
    (hf0 : f 0 = 1)
    (hrec : ∀ e : ℕ, f (e + 2) = f 1 * f (e + 1) - (q : ℤ) * f e)
    (hhasse : |(f 1 : ℝ)| ≤ 2 * Real.sqrt q) (e : ℕ) :
    |(f e : ℝ)| ≤ (sigma 0 (q ^ e) : ℝ) * Real.sqrt ((q ^ e : ℕ) : ℝ) :=
  (abs_le_mul_rpow_of_quadratic_recurrence hf0 hrec hhasse e).trans_eq
    (mul_rpow_half_eq_sigma_zero_mul_sqrt hq e)

/-- Bad-prime multiplicative recurrence bound: if $f : \mathbb{N} \to \mathbb{Z}$ satisfies
$f(0) = 1$, $f(e + 1) = f(1) f(e)$ for all $e \in \mathbb{N}$, and $|f(1)| \le 1$, then
$|f(e)| \le 1$ for every $e \in \mathbb{N}$. -/
theorem abs_le_one_of_mul_recurrence {f : ℕ → ℤ}
    (hf0 : f 0 = 1) (hrec : ∀ e : ℕ, f (e + 1) = f 1 * f e)
    (hbad : |(f 1 : ℝ)| ≤ 1) (e : ℕ) :
    |(f e : ℝ)| ≤ 1 := by
  have hfe : f e = f 1 ^ e := by
    induction e with
    | zero => simp [hf0]
    | succ d ih => rw [hrec d, ih, pow_succ']
  rw [hfe, Int.cast_pow, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hbad

/-- For any prime $q$ and exponent $e \in \mathbb{N}$, $1 \le \sigma_0(q^e)\sqrt{q^e}$. -/
theorem one_le_sigma_zero_mul_sqrt_prime_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    1 ≤ (sigma 0 (q ^ e) : ℝ) * Real.sqrt ((q ^ e : ℕ) : ℝ) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  rw [sigma_zero_apply_prime_pow hq]
  have h1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
  have h2 : (1 : ℝ) ≤ Real.sqrt ((q ^ e : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), one_pow, Nat.cast_pow]
    exact one_le_pow₀ hq1
  nlinarith

/-- For any prime $q$, a sequence $f : \mathbb{N} \to \mathbb{Z}$ satisfying $f(0) = 1$,
$f(e + 1) = f(1) f(e)$, and $|f(1)| \le 1$ obeys $|f(e)| \le \sigma_0(q^e)\sqrt{q^e}$ for all
$e \in \mathbb{N}$. -/
theorem abs_le_sigma_zero_mul_sqrt_of_mul_recurrence {q : ℕ} (hq : q.Prime) {f : ℕ → ℤ}
    (hf0 : f 0 = 1) (hrec : ∀ e : ℕ, f (e + 1) = f 1 * f e)
    (hbad : |(f 1 : ℝ)| ≤ 1) (e : ℕ) :
    |(f e : ℝ)| ≤ (sigma 0 (q ^ e) : ℝ) * Real.sqrt ((q ^ e : ℕ) : ℝ) :=
  (abs_le_one_of_mul_recurrence hf0 hrec hbad e).trans (one_le_sigma_zero_mul_sqrt_prime_pow hq e)

/-- Multiplicative globalization of Hasse–Euler prime-power bounds: if $N \in \mathbb{N}$ and
$a : \mathbb{N} \to \mathbb{Z}$ satisfies $a(1) = 1$, $a(m n) = a(m) a(n)$ for coprime $m, n$, the
good-prime quadratic recurrence with $|a(q)| \le 2\sqrt{q}$ for primes $q \nmid N$, and the
bad-prime multiplicative recurrence with $|a(q)| \le 1$ for primes $q \mid N$, then
$|a(n)| \le \sigma_0(n)\sqrt{n}$ for every $n \ne 0$. -/
theorem abs_le_sigma_zero_mul_sqrt_of_euler_recurrence (N : ℕ) {a : ℕ → ℤ}
    (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hgood : ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      |(a q : ℝ)| ≤ 2 * Real.sqrt q ∧
        ∀ e : ℕ, a (q ^ (e + 2)) = a q * a (q ^ (e + 1)) - (q : ℤ) * a (q ^ e))
    (hbad : ∀ q : ℕ, q.Prime → q ∣ N →
      |(a q : ℝ)| ≤ 1 ∧ ∀ e : ℕ, a (q ^ (e + 1)) = a q * a (q ^ e))
    {n : ℕ} (hn : n ≠ 0) :
    |(a n : ℝ)| ≤ (sigma 0 n : ℝ) * Real.sqrt n := by
  have hlocal : ∀ q : ℕ, q.Prime → ∀ e : ℕ,
      |(a (q ^ e) : ℝ)| ≤ (sigma 0 (q ^ e) : ℝ) * Real.sqrt ((q ^ e : ℕ) : ℝ) := by
    intro q hq e
    by_cases hqN : q ∣ N
    · obtain ⟨hb1, hbrec⟩ := hbad q hq hqN
      exact abs_le_sigma_zero_mul_sqrt_of_mul_recurrence hq (f := fun d ↦ a (q ^ d))
        (by simp [ha1]) (fun d ↦ by simpa [pow_one] using hbrec d)
        (by simpa [pow_one] using hb1) e
    · obtain ⟨hg1, hgrec⟩ := hgood q hq hqN
      exact abs_le_sigma_zero_mul_sqrt_of_quadratic_recurrence hq (f := fun d ↦ a (q ^ d))
        (by simp [ha1]) (fun d ↦ by simpa [pow_one] using hgrec d)
        (by simpa [pow_one] using hg1) e
  have han : a n = n.factorization.prod (fun p k ↦ a (p ^ k)) :=
    Nat.multiplicative_factorization a hmul ha1 hn
  have hsn : sigma 0 n = n.factorization.prod (fun p k ↦ sigma 0 (p ^ k)) :=
    isMultiplicative_sigma.multiplicative_factorization (sigma 0) hn
  have hnp : n.factorization.prod (fun p k ↦ p ^ k) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have hsqrt_prod :
      Real.sqrt n =
        ∏ x ∈ n.factorization.support, Real.sqrt ((x ^ n.factorization x : ℕ) : ℝ) := by
    conv_lhs => rw [← hnp, Finsupp.prod]
    rw [Nat.cast_prod]
    induction n.factorization.support using Finset.cons_induction with
    | empty => simp
    | cons p s hp ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Real.sqrt_mul (by positivity), ih]
  rw [han, hsn, hsqrt_prod]
  simp only [Finsupp.prod]
  rw [Int.cast_prod, Finset.abs_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)
  exact hlocal p hp_prime (n.factorization p)

/-- Specialization of
`PaperLib.ArithmeticFunction.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence` to a multiplicative
`ArithmeticFunction ℤ`. -/
theorem IsMultiplicative.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence
    {a : _root_.ArithmeticFunction ℤ} (ha : a.IsMultiplicative) (N : ℕ)
    (hgood : ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      |(a q : ℝ)| ≤ 2 * Real.sqrt q ∧
        ∀ e : ℕ, a (q ^ (e + 2)) = a q * a (q ^ (e + 1)) - (q : ℤ) * a (q ^ e))
    (hbad : ∀ q : ℕ, q.Prime → q ∣ N →
      |(a q : ℝ)| ≤ 1 ∧ ∀ e : ℕ, a (q ^ (e + 1)) = a q * a (q ^ e))
    {n : ℕ} (hn : n ≠ 0) :
    |(a n : ℝ)| ≤ (sigma 0 n : ℝ) * Real.sqrt n :=
  PaperLib.ArithmeticFunction.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence N ha.map_one
    (fun _ _ hmn ↦ ha.map_mul_of_coprime hmn) hgood hbad hn

/-- For every real exponent $r > 1$, the divisor Dirichlet series $\sum_{n=0}^\infty \sigma_0(n)
n^{-r}$ (with $\sigma_0(0) = 0$) is summable over $\mathbb{N}$. -/
theorem summable_sigma_zero_mul_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ (sigma 0 n : ℝ) * (n : ℝ) ^ (-r)) := by
  have hz : LSeriesSummable ↗zeta (r : ℂ) := by
    rw [LSeriesSummable_zeta_iff, Complex.ofReal_re]
    exact hr
  have hmul : LSeriesSummable ↗((zeta : _root_.ArithmeticFunction ℂ) * zeta) (r : ℂ) :=
    LSeriesSummable_mul hz hz
  have hsigma_eq :
      ((zeta : _root_.ArithmeticFunction ℂ) * zeta) = (sigma 0 : _root_.ArithmeticFunction ℂ) := by
    have h1 : zeta * zeta = sigma 0 := by
      rw [← pow_zero_eq_zeta]
      nth_rw 1 [pow_zero_eq_zeta]
      exact zeta_mul_pow_eq_sigma
    rw [← natCoe_mul, h1]
  rw [hsigma_eq] at hmul
  refine hmul.norm.congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [_root_.LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re]
    simp only [natCoe_apply, Complex.norm_natCast, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]

/-- For every real exponent $r > 1$, the positive-integer divisor series
$\sum_{n=0}^\infty \sigma_0(n + 1) (n + 1)^{-r}$ is summable. -/
theorem summable_sigma_zero_succ_mul_rpow_neg {r : ℝ} (hr : 1 < r) :
    Summable (fun n : ℕ ↦ (sigma 0 (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-r)) :=
  (summable_nat_add_iff 1).mpr (summable_sigma_zero_mul_rpow_neg hr)

end HasseEulerBounds

end ArithmeticFunction

namespace LSeries

open _root_.LSeries

/-- For any integer sequence $a : \mathbb{N} \to \mathbb{Z}$ bounded by $|a(n)| \le
\sigma_0(n)\sqrt{n}$ for all $n \ne 0$, the norm series $\sum_{n=0}^\infty \|\mathrm{term}(a, s,
n)\|$ converges at every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 3/2$. -/
theorem summable_norm_term_of_abs_le_sigma_zero_mul_sqrt {a : ℕ → ℤ}
    (ha : ∀ n : ℕ, n ≠ 0 →
      |(a n : ℝ)| ≤ (_root_.ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt n)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun n : ℕ ↦ ‖term (fun m ↦ (a m : ℂ)) s n‖) := by
  have hr : 1 < s.re - 1 / 2 := by linarith
  have hmaj := PaperLib.ArithmeticFunction.summable_sigma_zero_mul_rpow_neg hr
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_term_eq, ite_eq_right hn]
    have hnorm_a : ‖(a n : ℂ)‖ = |(a n : ℝ)| := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_a, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    calc
      |(a n : ℝ)| * (n : ℝ) ^ (-s.re)
        ≤ ((_root_.ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt n) * (n : ℝ) ^ (-s.re) := by
          gcongr
          exact ha n hn
      _ = (_root_.ArithmeticFunction.sigma 0 n : ℝ) * (n : ℝ) ^ (-(s.re - 1 / 2)) := by
          rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn_pos]
          congr 2
          ring

/-- For any integer sequence $a : \mathbb{N} \to \mathbb{Z}$ bounded by $|a(n)| \le
\sigma_0(n)\sqrt{n}$ for all $n \ne 0$, the Dirichlet $L$-series of $a$ converges absolutely at
every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 3/2$. -/
theorem lSeriesSummable_of_abs_le_sigma_zero_mul_sqrt {a : ℕ → ℤ}
    (ha : ∀ n : ℕ, n ≠ 0 →
      |(a n : ℝ)| ≤ (_root_.ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt n)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
  Summable.of_norm (summable_norm_term_of_abs_le_sigma_zero_mul_sqrt ha hs)

/-- Shifted positive-integer form $\sum_{n=0}^\infty a(n + 1) (n + 1)^{-s}$ of absolute Dirichlet
series convergence on $\mathrm{Re}(s) > 3/2$ under $|a(n)| \le \sigma_0(n)\sqrt{n}$. -/
theorem summable_succ_mul_cpow_neg_of_abs_le_sigma_zero_mul_sqrt {a : ℕ → ℤ}
    (ha : ∀ n : ℕ, n ≠ 0 →
      |(a n : ℝ)| ≤ (_root_.ArithmeticFunction.sigma 0 n : ℝ) * Real.sqrt n)
    {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable (fun n : ℕ ↦ (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ ↦ term (fun m ↦ (a m : ℂ)) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr (lSeriesSummable_of_abs_le_sigma_zero_mul_sqrt ha hs)
  refine h1.congr fun n ↦ ?_
  rw [term_of_ne_zero (Nat.succ_ne_zero n), Complex.cpow_neg, div_eq_mul_inv]

/-- Any multiplicative sequence $a : \mathbb{N} \to \mathbb{Z}$ satisfying Hasse–Euler good-prime
and bad-prime recurrences away from and at $N \in \mathbb{N}$ has an absolutely convergent Dirichlet
$L$-series on $\mathrm{Re}(s) > 3/2$. -/
theorem lSeriesSummable_of_euler_recurrence (N : ℕ) {a : ℕ → ℤ}
    (ha1 : a 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n)
    (hgood : ∀ q : ℕ, q.Prime → ¬ q ∣ N →
      |(a q : ℝ)| ≤ 2 * Real.sqrt q ∧
        ∀ e : ℕ, a (q ^ (e + 2)) = a q * a (q ^ (e + 1)) - (q : ℤ) * a (q ^ e))
    (hbad : ∀ q : ℕ, q.Prime → q ∣ N →
      |(a q : ℝ)| ≤ 1 ∧ ∀ e : ℕ, a (q ^ (e + 1)) = a q * a (q ^ e))
    {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
  lSeriesSummable_of_abs_le_sigma_zero_mul_sqrt
    (fun _ hn ↦
      PaperLib.ArithmeticFunction.abs_le_sigma_zero_mul_sqrt_of_euler_recurrence
        N ha1 hmul hgood hbad hn)
    hs

end LSeries

/-! ### Fricke–Atkin–Lehner Cusp Kernels and Entire Mellin Continuation -/

namespace MeasureTheory

open _root_.MeasureTheory

/-- A function $g : \mathbb{R} \to \mathbb{C}$ is a weight-$k$ Fricke kernel with root number
$w \in \mathbb{C}$ (for an arbitrary real weight $k \in \mathbb{R}$) if $w^2 = 1$, $g$ is continuous
on $(0, \infty)$, $g(y) = O(e^{-c y})$ as $y \to +\infty$ for some $c > 0$, and $g(y^{-1}) =
w\,y^k\,g(y)$ for all $y > 0$. -/
class IsFrickeKernel (k : ℝ) (w : ℂ) (g : ℝ → ℂ) : Prop where
  /-- The root number $w \in \mathbb{C}$ is an involution ($w^2 = 1$). -/
  sq_eq_one : w ^ 2 = 1
  /-- Continuity of the cusp kernel $g$ on the positive half-line $(0, \infty)$. -/
  continuousOn : ContinuousOn g (Ioi 0)
  /-- Exponential decay $g(y) = O(e^{-c y})$ as $y \to +\infty$ for some $c > 0$. -/
  exists_isBigO_exp : ∃ c : ℝ, 0 < c ∧ g =O[atTop] fun y ↦ Real.exp (-c * y)
  /-- Fricke–Atkin–Lehner inversion symmetry $g(y^{-1}) = w\,y^k\,g(y)$ for $y > 0$. -/
  map_inv : ∀ y : ℝ, 0 < y → g y⁻¹ = w * ((y ^ k : ℝ) : ℂ) * g y

/-- Equivalence characterization of `PaperLib.MeasureTheory.IsFrickeKernel`. -/
theorem isFrickeKernel_iff {k : ℝ} {w : ℂ} {g : ℝ → ℂ} :
    IsFrickeKernel k w g ↔
      w ^ 2 = 1 ∧ ContinuousOn g (Ioi 0) ∧
        (∃ c : ℝ, 0 < c ∧ g =O[atTop] fun y ↦ Real.exp (-c * y)) ∧
        ∀ y : ℝ, 0 < y → g y⁻¹ = w * ((y ^ k : ℝ) : ℂ) * g y :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

section FrickeKernelProperties

variable {k : ℝ} {w : ℂ} {g : ℝ → ℂ}

/-- The root number $w$ of any Fricke kernel has complex norm $\|w\| = 1$. -/
theorem IsFrickeKernel.norm_rootNumber (hg : IsFrickeKernel k w g) : ‖w‖ = 1 := by
  have h1 : ‖w‖ ^ 2 = 1 := by
    rw [← norm_pow, hg.sq_eq_one, norm_one]
  nlinarith [norm_nonneg w]

/-- The root number $w$ of any Fricke kernel is nonzero. -/
theorem IsFrickeKernel.ne_zero_rootNumber (hg : IsFrickeKernel k w g) : w ≠ 0 := fun hw0 ↦
  (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [hw0] using hg.sq_eq_one)

/-- Scalar multiples of a weight-$k$ Fricke kernel with root number $w$ remain weight-$k$ Fricke
kernels with root number $w$. -/
theorem IsFrickeKernel.smul (hg : IsFrickeKernel k w g) (a : ℂ) :
    IsFrickeKernel k w (fun y ↦ a * g y) where
  sq_eq_one := hg.sq_eq_one
  continuousOn := continuousOn_const.mul hg.continuousOn
  exists_isBigO_exp := by
    obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
    exact ⟨c, hc, htop.const_mul_left a⟩
  map_inv := fun y hy ↦ by
    rw [hg.map_inv y hy]
    ring

/-- Whenever $w^2 = 1$, the zero function $0 : \mathbb{R} \to \mathbb{C}$ is a weight-$k$ Fricke
kernel with root number $w$. -/
theorem IsFrickeKernel.zero (k : ℝ) {w : ℂ} (hw : w ^ 2 = 1) :
    IsFrickeKernel k w 0 where
  sq_eq_one := hw
  continuousOn := continuousOn_const
  exists_isBigO_exp := ⟨1, zero_lt_one, isBigO_zero _ _⟩
  map_inv := fun _ _ ↦ by simp

/-- The constant function $1 : \mathbb{R} \to \mathbb{C}$ is never a Fricke kernel for any weight
$k \in \mathbb{R}$ and root number $w \in \mathbb{C}$. -/
theorem not_isFrickeKernel_const_one (k : ℝ) (w : ℂ) :
    ¬ IsFrickeKernel k w (fun _ : ℝ ↦ (1 : ℂ)) := by
  intro hg
  obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
  have ho : (fun _ : ℝ ↦ (1 : ℂ)) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    refine htop.trans_isLittleO ?_
    simpa [Real.rpow_zero] using isLittleO_exp_neg_mul_rpow_atTop hc 0
  obtain ⟨x, hx⟩ := eventually_atTop.mp (ho.def (by positivity : (0 : ℝ) < 1 / 2))
  have hx' := hx x le_rfl
  norm_num at hx'

/-- When $k > 0$, a weight-$k$ Fricke kernel $g$ with root number $w$ canonically induces a
self-dual `WeakFEPair ℂ` with vanishing constant terms at $+\infty$. -/
noncomputable def IsFrickeKernel.toWeakFEPair (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    WeakFEPair ℂ where
  f := g
  g := g
  k := k
  ε := w
  f₀ := 0
  g₀ := 0
  hf_int := hg.continuousOn.locallyIntegrableOn measurableSet_Ioi
  hg_int := hg.continuousOn.locallyIntegrableOn measurableSet_Ioi
  hk := hk
  hε := hg.ne_zero_rootNumber
  h_feq := fun x hx ↦ by
    simpa [one_div, smul_eq_mul, mul_assoc] using hg.map_inv x hx
  hf_top := fun r ↦ by
    obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
    simpa only [sub_zero] using htop.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO
  hg_top := fun r ↦ by
    obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
    simpa only [sub_zero] using htop.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO

/-- The first kernel component `f` of `hg.toWeakFEPair hk` is `g`. -/
@[simp, grind =]
theorem IsFrickeKernel.toWeakFEPair_f (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    (hg.toWeakFEPair hk).f = g := by rfl

/-- The second kernel component `g` of `hg.toWeakFEPair hk` is `g`. -/
@[simp, grind =]
theorem IsFrickeKernel.toWeakFEPair_g (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    (hg.toWeakFEPair hk).g = g := by rfl

/-- The weight component `k` of `hg.toWeakFEPair hk` is `k`. -/
@[simp, grind =]
theorem IsFrickeKernel.toWeakFEPair_k (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    (hg.toWeakFEPair hk).k = k := by rfl

/-- The root-number component `ε` of `hg.toWeakFEPair hk` is `w`. -/
@[simp, grind =]
theorem IsFrickeKernel.toWeakFEPair_eps (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    (hg.toWeakFEPair hk).ε = w := by rfl

/-- The `WeakFEPair` attached to a positive-weight Fricke kernel is a strong functional-equation
pair (`IsStrongFEPair`). -/
theorem IsFrickeKernel.isStrongFEPair_toWeakFEPair (hg : IsFrickeKernel k w g) (hk : 0 < k) :
    IsStrongFEPair (hg.toWeakFEPair hk) := by exact ⟨rfl, rfl⟩

/-- Rapid origin decay: for any real weight $k \in \mathbb{R}$, a Fricke kernel $g$ satisfies
$g(y) = O(y^{-b})$ as $y \to 0^+$ for every $b \in \mathbb{R}$. -/
theorem IsFrickeKernel.isBigO_rpow_nhdsGT_zero (hg : IsFrickeKernel k w g) (b : ℝ) :
    g =O[𝓝[>] 0] fun y : ℝ ↦ y ^ (-b) := by
  obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
  have hpow : (fun t : ℝ ↦ Real.exp (-c * t)) =O[atTop] fun t : ℝ ↦ t ^ (b - k) :=
    (isLittleO_exp_neg_mul_rpow_atTop hc (b - k)).isBigO
  have hinv := (htop.trans hpow).comp_tendsto tendsto_inv_nhdsGT_zero
  rw [isBigO_iff] at hinv ⊢
  obtain ⟨C, hC⟩ := hinv
  refine ⟨C, ?_⟩
  rw [eventually_nhdsWithin_iff] at hC ⊢
  filter_upwards [hC] with y hy (hy0 : 0 < y)
  have hfe : g y = w * (((y⁻¹) ^ k : ℝ) : ℂ) * g y⁻¹ := by
    simpa [inv_inv] using hg.map_inv y⁻¹ (inv_pos.mpr hy0)
  have hyinv := hy hy0
  simp only [Function.comp_apply] at hyinv
  rw [hfe, norm_mul, norm_mul, hg.norm_rootNumber, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hy0.le) k)]
  have h1 : (y⁻¹) ^ k * ‖g y⁻¹‖ ≤ (y⁻¹) ^ k * (C * ‖(y⁻¹) ^ (b - k)‖) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hy0.le) _),
    Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
  calc
    (y⁻¹) ^ k * (C * (y⁻¹) ^ (b - k))
      = C * ((y⁻¹) ^ k * (y⁻¹) ^ (b - k)) := by ring
    _ = C * (y⁻¹) ^ b := by
      rw [← Real.rpow_add (inv_pos.mpr hy0)]
      ring_nf
    _ = C * y ^ (-b) := by
      rw [Real.inv_rpow hy0.le, Real.rpow_neg hy0.le]

/-- Global Mellin convergence: the Mellin integral of any Fricke kernel $g$ converges absolutely at
every complex argument $s \in \mathbb{C}$. -/
theorem IsFrickeKernel.mellinConvergent (hg : IsFrickeKernel k w g) (s : ℂ) :
    MellinConvergent g s := by
  obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
  exact mellinConvergent_of_isBigO_rpow_exp hc
    (hg.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    htop (hg.isBigO_rpow_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- Entire analytic continuation: for any real weight $k \in \mathbb{R}$, the Mellin transform
$s \mapsto \Lambda(g, s)$ of a weight-$k$ Fricke kernel $g$ is entire (`Differentiable ℂ`) on
$\mathbb{C}$. -/
theorem IsFrickeKernel.differentiable_mellin (hg : IsFrickeKernel k w g) :
    Differentiable ℂ (mellin g) := fun s ↦ by
  obtain ⟨c, hc, htop⟩ := hg.exists_isBigO_exp
  exact mellin_differentiableAt_of_isBigO_rpow_exp hc
    (hg.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    htop (hg.isBigO_rpow_nhdsGT_zero (s.re - 1)) (sub_one_lt s.re)

/-- The symmetric split-Mellin integrand $y \mapsto g(y)(y^{s - 1} + w\,y^{k - 1 - s})$ of a
weight-$k$ Fricke kernel is Bochner integrable on $(1, \infty)$ for every $s \in \mathbb{C}$. -/
theorem IsFrickeKernel.integrableOn_Ioi_one (hg : IsFrickeKernel k w g) (s : ℂ) :
    IntegrableOn
      (fun y : ℝ ↦ g y * ((y : ℂ) ^ (s - 1) + w * (y : ℂ) ^ ((k : ℂ) - 1 - s)))
      (Ioi 1) := by
  have h1 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y) (Ioi 1) :=
    (hg.mellinConvergent s).mono_set (Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (((k : ℂ) - s) - 1) • g y) (Ioi 1) :=
    (hg.mellinConvergent ((k : ℂ) - s)).mono_set (Ioi_subset_Ioi zero_le_one)
  have hsum : IntegrableOn
      (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y + w • ((y : ℂ) ^ (((k : ℂ) - s) - 1) • g y))
      (Ioi 1) := h1.add (h2.smul w)
  refine hsum.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [show (k : ℂ) - s - 1 = (k : ℂ) - 1 - s by ring]
  ring

/-- Symmetric $(1, \infty)$ integral representation: for any Fricke kernel $g$ of real weight $k$
and root number $w$, $\Lambda(g, s) = \int_1^\infty g(y)(y^{s - 1} + w\,y^{k - 1 - s})\,dy$ for
every $s \in \mathbb{C}$. -/
theorem IsFrickeKernel.mellin_eq_integral_Ioi_one (hg : IsFrickeKernel k w g) (s : ℂ) :
    mellin g s =
      ∫ y : ℝ in Ioi 1, g y * ((y : ℂ) ^ (s - 1) + w * (y : ℂ) ^ ((k : ℂ) - 1 - s)) := by
  -- Step 1: Decompose g = G + H a.e. on (0, ∞) via the upper-half indicator G = 1_{(1, ∞)} g.
  let G : ℝ → ℂ := (Ioi 1).indicator g
  let H : ℝ → ℂ := fun x ↦ w • (x : ℂ) ^ (-(k : ℂ)) • G x⁻¹
  have hG : MellinConvergent G s :=
    (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
      ((hg.mellinConvergent s).mono_set (Ioi_subset_Ioi zero_le_one))
  have hG_dual : MellinConvergent G ((k : ℂ) - s) :=
    (TauCeti.mellinConvergent_indicator_Ioi_iff zero_le_one).mpr
      ((hg.mellinConvergent ((k : ℂ) - s)).mono_set (Ioi_subset_Ioi zero_le_one))
  have hinv : MellinConvergent (fun x ↦ G x⁻¹) (s - (k : ℂ)) := by
    have h := (MellinConvergent.comp_rpow (f := G) (s := s - (k : ℂ)) (a := -1) (by norm_num)).mpr
      (by simpa only [Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_sub]
        using hG_dual)
    simpa only [Real.rpow_neg_one] using h
  have hH : MellinConvergent H s := by
    refine MellinConvergent.const_smul ?_ w
    refine MellinConvergent.cpow_smul.mpr ?_
    simpa only [sub_eq_add_neg] using hinv
  have hae : Filter.EventuallyEq (ae (volume.restrict (Ioi (0 : ℝ))))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t)
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • (G t + H t)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 (hx0 : 0 < x)
    have hx_ne : x ≠ 1 := by simpa using hx1
    congr 1
    rcases lt_trichotomy 1 x with hgt | heq | hlt
    · have hxinv : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).mpr hgt.le
      simp [G, H, indicator_of_mem (mem_Ioi.mpr hgt), indicator_of_notMem (notMem_Ioi.mpr hxinv)]
    · exact absurd heq.symm hx_ne
    · have hxinv : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hlt
      have hfe : g x = w * (((x⁻¹) ^ k : ℝ) : ℂ) * g x⁻¹ := by
        simpa [inv_inv] using hg.map_inv x⁻¹ (inv_pos.mpr hx0)
      have hpow : (x : ℂ) ^ (-(k : ℂ)) = (((x⁻¹) ^ k : ℝ) : ℂ) := by
        rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, Complex.ofReal_cpow hx0.le,
          Complex.ofReal_neg]
      simp only [G, H, indicator_of_notMem (notMem_Ioi.mpr hlt.le), zero_add,
        indicator_of_mem (mem_Ioi.mpr hxinv), smul_eq_mul, hpow, hfe, mul_assoc]
  -- Step 2: Evaluate mellin H s = w * mellin G (k - s) via Haar inversion.
  have hm1 : mellin g s = mellin (fun x ↦ G x + H x) s :=
    integral_congr_ae hae
  rw [hm1, (hasMellin_add hG hH).2]
  have hmH : mellin H s = w * mellin G ((k : ℂ) - s) := by
    change mellin (fun x ↦ w • ((x : ℂ) ^ (-(k : ℂ)) • G x⁻¹)) s = w * mellin G ((k : ℂ) - s)
    rw [mellin_const_smul, mellin_cpow_smul, mellin_comp_inv]
    simp only [smul_eq_mul, neg_add_rev, neg_neg, sub_eq_add_neg, add_comm (k : ℂ) (-s)]
  -- Step 3: Recombine both upper-half integrals on (1, ∞).
  rw [hmH, TauCeti.mellin_indicator_Ioi _ zero_le_one, TauCeti.mellin_indicator_Ioi _ zero_le_one]
  have h1 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y) (Ioi 1) :=
    (hg.mellinConvergent s).mono_set (Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (((k : ℂ) - s) - 1) • g y) (Ioi 1) :=
    (hg.mellinConvergent ((k : ℂ) - s)).mono_set (Ioi_subset_Ioi zero_le_one)
  rw [← integral_const_mul, ← integral_add h1 (h2.const_mul w)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [smul_eq_mul]
  rw [show (k : ℂ) - s - 1 = (k : ℂ) - 1 - s by ring]
  ring

/-- Functional equation $\Lambda(g, k - s) = w\,\Lambda(g, s)$ for any weight-$k$ Fricke kernel $g$
with root number $w$ and every $s \in \mathbb{C}$. -/
theorem IsFrickeKernel.mellin_sub (hg : IsFrickeKernel k w g) (s : ℂ) :
    mellin g ((k : ℂ) - s) = w * mellin g s := by
  rw [hg.mellin_eq_integral_Ioi_one ((k : ℂ) - s), hg.mellin_eq_integral_Ioi_one s,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [show (k : ℂ) - s - 1 = (k : ℂ) - 1 - s by ring,
    show (k : ℂ) - 1 - ((k : ℂ) - s) = s - 1 by ring]
  linear_combination -g y * (y : ℂ) ^ ((k : ℂ) - 1 - s) * hg.sq_eq_one

/-- Symmetric form $\Lambda(g, s) = w\,\Lambda(g, k - s)$ of the Fricke–Mellin functional equation
for every $s \in \mathbb{C}$. -/
theorem IsFrickeKernel.mellin_eq_mul_mellin_sub (hg : IsFrickeKernel k w g) (s : ℂ) :
    mellin g s = w * mellin g ((k : ℂ) - s) := by
  rw [hg.mellin_sub s, ← mul_assoc, ← sq, hg.sq_eq_one, one_mul]

/-- Forced central vanishing: if $g$ is a weight-$k$ Fricke kernel with root number $w = -1$, then
its central Mellin value $\Lambda(g, k/2)$ vanishes. -/
theorem IsFrickeKernel.mellin_div_two_eq_zero (hg : IsFrickeKernel k (-1) g) :
    mellin g ((k : ℂ) / 2) = 0 := by
  have hfe := hg.mellin_sub ((k : ℂ) / 2)
  rw [show (k : ℂ) - (k : ℂ) / 2 = (k : ℂ) / 2 by ring] at hfe
  linear_combination hfe / 2

/-- Real-coerced central vanishing $\Lambda(g, \uparrow(k / 2)) = 0$ when $w = -1$. -/
theorem IsFrickeKernel.mellin_ofReal_div_two_eq_zero (hg : IsFrickeKernel k (-1) g) :
    mellin g ((k / 2 : ℝ) : ℂ) = 0 := by
  simpa [Complex.ofReal_div] using hg.mellin_div_two_eq_zero

end FrickeKernelProperties

/-! ### Explicit Positive and Negative Root-Number Realizations -/

section ExplicitRealizations

/-- Canonical weight-$k$ Fricke cusp kernel with positive root number $w = +1$, equal to
$y^{-k/2} e^{-(y + y^{-1})}$ for $y > 0$ and $0$ for $y \le 0$. -/
noncomputable def frickePlusKernel (k : ℝ) : ℝ → ℂ :=
  fun y ↦ if 0 < y then ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹))) else 0

/-- Canonical weight-$k$ Fricke cusp kernel with negative root number $w = -1$, equal to
$(\log y)\,y^{-k/2} e^{-(y + y^{-1})}$ for $y > 0$ and $0$ for $y \le 0$. -/
noncomputable def frickeMinusKernel (k : ℝ) : ℝ → ℂ :=
  fun y ↦
    if 0 < y then
      (Real.log y : ℂ) * ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹)))
    else 0

/-- Definitional unfolding of `PaperLib.MeasureTheory.frickePlusKernel`. -/
theorem frickePlusKernel_def (k : ℝ) :
    frickePlusKernel k = fun y ↦
      if 0 < y then ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹))) else 0 := by
  rfl

/-- Value of `PaperLib.MeasureTheory.frickePlusKernel` on $(0, \infty)$. -/
@[simp, grind =]
theorem frickePlusKernel_of_pos (k : ℝ) {y : ℝ} (hy : 0 < y) :
    frickePlusKernel k y = ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹))) :=
  ite_eq_left hy

/-- `PaperLib.MeasureTheory.frickePlusKernel` vanishes on $(-\infty, 0]$. -/
@[simp, grind =]
theorem frickePlusKernel_of_nonpos (k : ℝ) {y : ℝ} (hy : y ≤ 0) : frickePlusKernel k y = 0 :=
  ite_eq_right (not_lt.mpr hy)

/-- Definitional unfolding of `PaperLib.MeasureTheory.frickeMinusKernel`. -/
theorem frickeMinusKernel_def (k : ℝ) :
    frickeMinusKernel k = fun y ↦
      if 0 < y then
        (Real.log y : ℂ) * ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹)))
      else 0 := by rfl

/-- Value of `PaperLib.MeasureTheory.frickeMinusKernel` on $(0, \infty)$. -/
@[simp, grind =]
theorem frickeMinusKernel_of_pos (k : ℝ) {y : ℝ} (hy : 0 < y) :
    frickeMinusKernel k y =
      (Real.log y : ℂ) * ((y ^ (-k / 2) : ℝ) : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹))) :=
  ite_eq_left hy

/-- `PaperLib.MeasureTheory.frickeMinusKernel` vanishes on $(-\infty, 0]$. -/
@[simp, grind =]
theorem frickeMinusKernel_of_nonpos (k : ℝ) {y : ℝ} (hy : y ≤ 0) : frickeMinusKernel k y = 0 :=
  ite_eq_right (not_lt.mpr hy)

private lemma isBigO_rpow_exp_half_atTop (r : ℝ) :
    (fun y : ℝ ↦ y ^ r) =O[atTop] fun y : ℝ ↦ Real.exp ((1 / 2) * y) := by
  have h1 := (isLittleO_exp_neg_mul_rpow_atTop (a := 1 / 2) (by positivity) (-r)).isBigO
  obtain ⟨C, _, hC⟩ := h1.exists_pos
  rw [isBigOWith_iff] at hC
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_gt_atTop 0] with y hy hy0
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)]
    at hy ⊢
  have hexp_pos : 0 < Real.exp ((1 / 2) * y) := Real.exp_pos _
  have hmul : 1 ≤ C * y ^ (-r) * Real.exp ((1 / 2) * y) := by
    have h2 : (Real.exp ((1 / 2) * y))⁻¹ ≤ C * y ^ (-r) := by
      simpa [neg_mul, Real.exp_neg] using hy
    rwa [inv_le_iff_one_le_mul₀ hexp_pos] at h2
  have h3 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hy0.le r)
  calc
    y ^ r = y ^ r * 1 := (mul_one _).symm
    _ ≤ y ^ r * (C * y ^ (-r) * Real.exp ((1 / 2) * y)) := h3
    _ = C * (y ^ r * y ^ (-r)) * Real.exp ((1 / 2) * y) := by ring
    _ = C * Real.exp ((1 / 2) * y) := by
      rw [← Real.rpow_add hy0, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma isBigO_log_mul_rpow_exp_half_atTop (r : ℝ) :
    (fun y : ℝ ↦ Real.log y * y ^ r) =O[atTop] fun y : ℝ ↦ Real.exp ((1 / 2) * y) := by
  have hlog : Real.log =O[atTop] fun y : ℝ ↦ y ^ (1 : ℝ) :=
    (isLittleO_log_rpow_atTop zero_lt_one).isBigO
  have hmul : (fun y : ℝ ↦ Real.log y * y ^ r) =O[atTop] fun y : ℝ ↦ y ^ (1 + r) := by
    refine (hlog.mul (isBigO_refl (fun y : ℝ ↦ y ^ r) atTop)).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with y hy0
    exact (Real.rpow_add hy0 1 r).symm
  exact hmul.trans (isBigO_rpow_exp_half_atTop (1 + r))

private lemma isBigO_ofReal_mul_exp_neg_add_inv {u : ℝ → ℝ}
    (hu : u =O[atTop] fun y : ℝ ↦ Real.exp ((1 / 2) * y)) :
    (fun y : ℝ ↦ (u y : ℂ) * Complex.ofReal (Real.exp (-(y + y⁻¹)))) =O[atTop]
      fun y : ℝ ↦ Real.exp (-(1 / 2) * y) := by
  obtain ⟨C, _, hC⟩ := hu.exists_pos
  rw [isBigOWith_iff] at hC
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_gt_atTop 0] with y hy hy0
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)] at hy
  calc
    ‖u y‖ * Real.exp (-(y + y⁻¹))
      ≤ (C * Real.exp ((1 / 2) * y)) * Real.exp (-y) :=
        mul_le_mul hy (Real.exp_le_exp.mpr (by linarith [inv_pos.mpr hy0]))
          (Real.exp_nonneg _) (by positivity)
    _ = C * Real.exp (-(1 / 2) * y) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuousOn_exp_neg_add_inv :
    ContinuousOn (fun y : ℝ ↦ Complex.ofReal (Real.exp (-(y + y⁻¹)))) (Ioi 0) :=
  Complex.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_id.add (continuousOn_inv₀.mono fun _ hy ↦ ne_of_gt hy)).neg)

private lemma inv_rpow_neg_half (k : ℝ) {y : ℝ} (hy : 0 < y) :
    (y⁻¹) ^ (-k / 2) = y ^ k * y ^ (-k / 2) := by
  rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, ← Real.rpow_add hy]
  congr 1
  ring

/-- For every real weight $k \in \mathbb{R}$, `PaperLib.MeasureTheory.frickePlusKernel k` is a
weight-$k$ Fricke kernel with root number $w = 1$. -/
theorem isFrickeKernel_frickePlusKernel (k : ℝ) :
    IsFrickeKernel k 1 (frickePlusKernel k) where
  sq_eq_one := one_pow 2
  continuousOn := by
    refine ContinuousOn.congr ?_ (fun y hy ↦ frickePlusKernel_of_pos k hy)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (ne_of_gt hy))).mul
      continuousOn_exp_neg_add_inv
  exists_isBigO_exp := by
    refine ⟨1 / 2, by positivity, ?_⟩
    refine (isBigO_ofReal_mul_exp_neg_add_inv (isBigO_rpow_exp_half_atTop (-k / 2))).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with y hy0
    exact (frickePlusKernel_of_pos k hy0).symm
  map_inv := fun y hy ↦ by
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
    rw [frickePlusKernel_of_pos k hyinv, frickePlusKernel_of_pos k hy, one_mul, inv_inv,
      add_comm y⁻¹ y, inv_rpow_neg_half k hy, Complex.ofReal_mul, mul_assoc]

/-- For every real weight $k \in \mathbb{R}$, `PaperLib.MeasureTheory.frickePlusKernel k` is
nonzero. -/
theorem frickePlusKernel_ne_zero (k : ℝ) : frickePlusKernel k ≠ 0 := by
  intro h0
  have h1 : frickePlusKernel k 1 = 0 := congr_fun h0 1
  rw [frickePlusKernel_of_pos k zero_lt_one, Real.one_rpow, Complex.ofReal_one, one_mul,
    Complex.ofReal_eq_zero] at h1
  exact (Real.exp_ne_zero _) h1

/-- For every real weight $k \in \mathbb{R}$, the central Mellin value $\Lambda(h_+, k/2)$ of
`PaperLib.MeasureTheory.frickePlusKernel k` is nonzero. -/
theorem mellin_frickePlusKernel_div_two_ne_zero (k : ℝ) :
    mellin (frickePlusKernel k) ((k : ℂ) / 2) ≠ 0 := by
  -- Step 1: Extract the real part of the central Mellin integral and simplify its integrand.
  have hconv : MellinConvergent (frickePlusKernel k) ((k : ℂ) / 2) :=
    (isFrickeKernel_frickePlusKernel k).mellinConvergent ((k : ℂ) / 2)
  intro hzero
  have hre_zero : (mellin (frickePlusKernel k) ((k : ℂ) / 2)).re = 0 := by
    rw [hzero, Complex.zero_re]
  have hint_re : IntegrableOn
      (fun t : ℝ ↦ ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re) (Ioi 0) :=
    Complex.reCLM.integrable_comp hconv
  have hre_int : (mellin (frickePlusKernel k) ((k : ℂ) / 2)).re =
      ∫ t : ℝ in Ioi 0, ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re := by
    simpa [mellin] using (Complex.reCLM.integral_comp_comm hconv).symm
  have hg_val : ∀ t : ℝ, 0 < t →
      ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re =
        t⁻¹ * Real.exp (-(t + t⁻¹)) := by
    intro t ht0
    have hpow : (t : ℂ) ^ ((k : ℂ) / 2 - 1) = ((t ^ (k / 2 - 1) : ℝ) : ℂ) := by
      have hexp : (k : ℂ) / 2 - 1 = ((k / 2 - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hexp, Complex.ofReal_cpow ht0.le]
    change ((t : ℂ) ^ ((k : ℂ) / 2 - 1) * frickePlusKernel k t).re =
      t⁻¹ * Real.exp (-(t + t⁻¹))
    rw [hpow, frickePlusKernel_of_pos k ht0, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    congr 1
    rw [← Real.rpow_add ht0]
    rw [show k / 2 - 1 + -k / 2 = -1 by ring, Real.rpow_neg_one]
  -- Step 2: Lower-bound the integral over (0, ∞) by its restriction to [1, 2].
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht ↦ zero_lt_one.trans_le ht.1
  have h_le_top :
      ∫ (t : ℝ) in Icc 1 2, ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re ≤
        ∫ (t : ℝ) in Ioi 0, ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re := by
    refine setIntegral_mono_set hint_re ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [hg_val t ht0]
    exact mul_nonneg (inv_nonneg.mpr ht0.le) (Real.exp_nonneg _)
  -- Step 3: Bound the integrand below by (1 / 2) * exp (-3) > 0 on [1, 2].
  have h_lower :
      (2 : ℝ)⁻¹ * Real.exp (-3) ≤
        ∫ (t : ℝ) in Icc 1 2, ((t : ℂ) ^ ((k : ℂ) / 2 - 1) • frickePlusKernel k t).re := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹ * Real.exp (-3)) (Icc 1 2) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hmono := setIntegral_mono_on hconst_int (hint_re.mono_set hsub) measurableSet_Icc
      fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        rw [hg_val t ht0]
        have ht_inv : (2 : ℝ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht.2
        have hexp_le : Real.exp (-3) ≤ Real.exp (-(t + t⁻¹)) := by
          apply Real.exp_le_exp.mpr
          have h1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht.1
          linarith [ht.2]
        exact mul_le_mul ht_inv hexp_le (by positivity) (by positivity)
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num : (1 : ℝ) ≤ 2),
      smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hmono
    exact hmono
  have hpos : 0 < (2 : ℝ)⁻¹ * Real.exp (-3) := by positivity
  linarith [hre_zero, hre_int, h_le_top, h_lower]

/-- For every real weight $k \in \mathbb{R}$, `PaperLib.MeasureTheory.frickeMinusKernel k` is a
weight-$k$ Fricke kernel with root number $w = -1$. -/
theorem isFrickeKernel_frickeMinusKernel (k : ℝ) :
    IsFrickeKernel k (-1) (frickeMinusKernel k) where
  sq_eq_one := by norm_num
  continuousOn := by
    refine ContinuousOn.congr ?_ (fun y hy ↦ frickeMinusKernel_of_pos k hy)
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono fun _ hy ↦ ne_of_gt hy)).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.rpow_const fun _ hy ↦ Or.inl (ne_of_gt hy)))).mul
      continuousOn_exp_neg_add_inv
  exists_isBigO_exp := by
    refine ⟨1 / 2, by positivity, ?_⟩
    refine (isBigO_ofReal_mul_exp_neg_add_inv
      (isBigO_log_mul_rpow_exp_half_atTop (-k / 2))).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with y hy0
    rw [frickeMinusKernel_of_pos k hy0, Complex.ofReal_mul]
  map_inv := fun y hy ↦ by
    have hyinv : 0 < y⁻¹ := inv_pos.mpr hy
    rw [frickeMinusKernel_of_pos k hyinv, frickeMinusKernel_of_pos k hy, Real.log_inv,
      Complex.ofReal_neg, inv_inv, add_comm y⁻¹ y, inv_rpow_neg_half k hy, Complex.ofReal_mul]
    ring

/-- For every real weight $k \in \mathbb{R}$, `PaperLib.MeasureTheory.frickeMinusKernel k` is
nonzero. -/
theorem frickeMinusKernel_ne_zero (k : ℝ) : frickeMinusKernel k ≠ 0 := by
  intro h0
  have he : frickeMinusKernel k (Real.exp 1) = 0 := congr_fun h0 (Real.exp 1)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [frickeMinusKernel_of_pos k he_pos, Real.log_exp, Complex.ofReal_one, one_mul,
    ← Complex.ofReal_mul, Complex.ofReal_eq_zero, mul_eq_zero] at he
  rcases he with hpow | hexp
  · exact (Real.rpow_pos_of_pos he_pos _).ne' hpow
  · exact (Real.exp_ne_zero _) hexp

/-- For every real weight $k \in \mathbb{R}$, the central Mellin value $\Lambda(h_-, k/2)$ of
`PaperLib.MeasureTheory.frickeMinusKernel k` vanishes. -/
theorem mellin_frickeMinusKernel_div_two_eq_zero (k : ℝ) :
    mellin (frickeMinusKernel k) ((k : ℂ) / 2) = 0 :=
  (isFrickeKernel_frickeMinusKernel k).mellin_div_two_eq_zero

end ExplicitRealizations

end MeasureTheory

end PaperLib
