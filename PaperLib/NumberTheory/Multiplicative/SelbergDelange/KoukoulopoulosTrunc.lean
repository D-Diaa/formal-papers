module

public import PaperLib.NumberTheory.SelbergDelange.Cofactor
public import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
public import PaperLib.NumberTheory.Multiplicative.SelbergDelange.QuantPNT

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.LSeries.Convolution
import TauCeti.Analysis.Analytic.Binomial

/-!
# Local Euler Co-Factors, Smooth Truncation, and Prime-Sum Abel Summation

This module provides the local Euler-factor analyticity, smooth multiplicative truncation, and
discrete Abel summation machinery used in the proof of Koukoulopoulos's asymptotic theorem for
multiplicative functions.

## Main declarations

- `PaperLib.multichoose_le_add_one_pow`, `PaperLib.norm_selbergDelangeCofactor_le_divisorPow`
- `PaperLib.localCofactor`, `PaperLib.localCofactor_one`,
  `PaperLib.localCofactor_eq_tsum_cofactor`, `PaperLib.differentiableOn_localCofactor`,
  `PaperLib.norm_localCofactor_le_rpow`, `PaperLib.norm_localCofactor_sub_one_le`,
  `PaperLib.norm_localCofactor_sub_linear_le`
- `PaperLib.localCofactorLogRem`, `PaperLib.exp_add_localCofactorLogRem`,
  `PaperLib.differentiableOn_localCofactorLogRem`, `PaperLib.norm_localCofactorLogRem_le`,
  `PaperLib.norm_iteratedDeriv_localCofactorLogRem_le`
- `PaperLib.gSmooth`, `PaperLib.fTrunc`, `PaperLib.fTrunc_eq_of_le`, `PaperLib.norm_fTrunc_le`,
  `PaperLib.LSeriesSummable_fTrunc`, `PaperLib.LSeries_fTrunc_eq_mul_riemannZetaPow`
- `PaperLib.exists_sum_primesLE_log_div_le`, `PaperLib.exists_cofactor_prime_log_sum_bound`,
  `PaperLib.norm_sum_primes_cofactor_cpow_le`
-/

public section

open scoped ArithmeticFunction Topology
open Filter MeasureTheory Metric Set

namespace PaperLib

/-! ### Multichoose and Co-Factor Norm Bounds -/

/-- For every nonnegative real $r \ge 0$ and $m \in \mathbb{N}$,
$\mathrm{multichoose}(r, m) \le (r + 1)^m$. -/
theorem multichoose_le_add_one_pow {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    Ring.multichoose r m ≤ (r + 1) ^ m := by
  have hfac_prod : ∀ n : ℕ, (n.factorial : ℝ) = ∏ i ∈ Finset.range n, ((i : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih, Nat.cast_add,
        Nat.cast_one, mul_comm]
  have heval : ∀ n : ℕ, Polynomial.eval r (ascPochhammer ℝ n) =
      ∏ i ∈ Finset.range n, (r + (i : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, heval m] at hfac
  have hprod : ∀ n : ℕ, ∏ i ∈ Finset.range n, (r + (i : ℝ)) ≤
      (n.factorial : ℝ) * (r + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hterm : r + (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (r + 1) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc (∏ i ∈ Finset.range n, (r + (i : ℝ))) * (r + (n : ℝ))
        _ ≤ ((n.factorial : ℝ) * (r + 1) ^ n) * (((n + 1 : ℕ) : ℝ) * (r + 1)) :=
            mul_le_mul ih hterm (by positivity) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) * ((r + 1) ^ n * (r + 1)) := by ring
  have hpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  nlinarith [hprod m]

/-- If $\|f(n)\| \le \tau_k(n)$ for all $n$ and $\|\alpha\| \le k$ ($k > 0$), then the
Selberg--Delange co-factor $g_\alpha(f) = f * \tau_{-\alpha}$ satisfies
$\|g_\alpha(f)(n)\| \le \tau_{2k}(n)$ for all $n \in \mathbb{N}$. -/
theorem norm_selbergDelangeCofactor_le_divisorPow {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) (n : ℕ) :
    ‖ArithmeticFunction.selbergDelangeCofactor α f n‖ ≤
      ArithmeticFunction.divisorPow (2 * k) n := by
  rw [ArithmeticFunction.selbergDelangeCofactor_def, ArithmeticFunction.mul_apply]
  calc ‖∑ x ∈ n.divisorsAntidiagonal, f x.1 * ArithmeticFunction.divisorPow (-α) x.2‖
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
        ‖f x.1 * ArithmeticFunction.divisorPow (-α) x.2‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.divisorPow k x.1 * ArithmeticFunction.divisorPow k x.2 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have h1 : ‖f x.1‖ ≤ ArithmeticFunction.divisorPow k x.1 := hf x.1
        have h2 : ‖ArithmeticFunction.divisorPow (-α) x.2‖ ≤
            ArithmeticFunction.divisorPow k x.2 := by
          refine (ArithmeticFunction.norm_divisorPow_le (-α) x.2).trans ?_
          rw [norm_neg]
          exact ArithmeticFunction.divisorPow_mono_left (norm_nonneg α) hα x.2
        exact mul_le_mul h1 h2 (norm_nonneg _)
          (ArithmeticFunction.divisorPow_nonneg hk.le x.1)
    _ = (ArithmeticFunction.divisorPow k * ArithmeticFunction.divisorPow k) n :=
        (ArithmeticFunction.mul_apply (f := ArithmeticFunction.divisorPow k)
          (g := ArithmeticFunction.divisorPow k) (n := n)).symm
    _ = ArithmeticFunction.divisorPow (2 * k) n := by
        rw [ArithmeticFunction.divisorPow_mul, show k + k = 2 * k by ring]

/-! ### Local Co-Factor Euler Factors and Analyticity -/

/-- The local Euler co-factor at prime $p$ and complex parameter $s$:
$F_p(s) = \left(\sum_{r = 0}^\infty f(p^r) p^{-rs}\right)(1 - p^{-s})^\alpha$. -/
noncomputable def localCofactor (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ ((r : ℂ) * s)) * (1 - (p : ℂ) ^ (-s)) ^ α

/-- Defining formula for `PaperLib.localCofactor`. -/
theorem localCofactor_def (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) :
    localCofactor α f p s =
      (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ ((r : ℂ) * s)) * (1 - (p : ℂ) ^ (-s)) ^ α := by rfl

/-- At $s = 1$, `localCofactor α f p 1` equals the ordered Euler-product local factor
$(\sum_{r=0}^\infty f(p^r)/p^r)(1 - 1/p)^\alpha$. -/
@[simp]
theorem localCofactor_one (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) :
    localCofactor α f p 1 =
      (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ r) * (1 - 1 / (p : ℂ)) ^ α := by
  simp only [localCofactor_def, mul_one, Complex.cpow_natCast, Complex.cpow_neg_one, one_div]

private lemma norm_prime_cpow_neg_eq {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]

private lemma prime_rpow_neg_lt_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) ^ (-σ) < 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hσ)

private lemma prime_cpow_mul_eq {p : ℕ} (hp : p.Prime) (s : ℂ) (r : ℕ) :
    ((p : ℂ) ^ ((r : ℂ) * s))⁻¹ = ((p : ℂ) ^ (-s)) ^ r := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  rw [← Complex.cpow_neg, ← Complex.cpow_nat_mul]
  congr 1; ring

/-- Power-series expansion of `localCofactor α f p s` in powers of $p^{-s}$ for every prime $p$
and $\mathrm{Re}(s) > 0$:
`localCofactor α f p s = ∑' m, selbergDelangeCofactor α f (p ^ m) * (p ^ (-s)) ^ m`. -/
theorem localCofactor_eq_tsum_cofactor {k : ℝ} (_hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    localCofactor α f p s =
      ∑' m : ℕ, ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) *
        ((p : ℂ) ^ (-s)) ^ m := by
  set z : ℂ := (p : ℂ) ^ (-s)
  have hz_norm : ‖z‖ = (p : ℝ) ^ (-s.re) := norm_prime_cpow_neg_eq hp s
  have hz_lt1 : ‖z‖ < 1 := hz_norm.symm ▸ prime_rpow_neg_lt_one hp hs
  have ha_summ : Summable (fun r : ℕ ↦ ‖f (p ^ r) * z ^ r‖) := by
    have hdom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := k)
      (x := ‖z‖) (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz_lt1)).summable
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rw [norm_mul, norm_pow]
    have hfr := hf (p ^ r)
    rw [ArithmeticFunction.divisorPow_prime_pow k hp r] at hfr
    exact mul_le_mul_of_nonneg_right hfr (pow_nonneg (norm_nonneg z) r)
  have hb_summ : Summable (fun r : ℕ ↦ ‖Ring.multichoose (-α) r * z ^ r‖) := by
    have hdom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := k)
      (x := ‖z‖) (by rw [abs_of_nonneg (norm_nonneg z)]; exact hz_lt1)).summable
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rw [norm_mul, norm_pow]
    have hmc : ‖Ring.multichoose (-α) r‖ ≤ Ring.multichoose k r := by
      have h1 := ArithmeticFunction.norm_divisorPow_le (-α) (p ^ r)
      rw [ArithmeticFunction.divisorPow_prime_pow (-α) hp r,
        ArithmeticFunction.divisorPow_prime_pow ‖-α‖ hp r, norm_neg] at h1
      have h2 := ArithmeticFunction.divisorPow_mono_left (norm_nonneg α) hα (p ^ r)
      rw [ArithmeticFunction.divisorPow_prime_pow ‖α‖ hp r,
        ArithmeticFunction.divisorPow_prime_pow k hp r] at h2
      exact h1.trans h2
    exact mul_le_mul_of_nonneg_right hmc (pow_nonneg (norm_nonneg z) r)
  have h1 : (∑' r : ℕ, f (p ^ r) / (p : ℂ) ^ ((r : ℂ) * s)) = ∑' r : ℕ, f (p ^ r) * z ^ r := by
    congr 1 with r
    rw [div_eq_mul_inv, prime_cpow_mul_eq hp s r]
  have h2 : (1 - z) ^ α = ∑' r : ℕ, Ring.multichoose (-α) r * z ^ r := by
    have hs' := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
      (r := -α) (z := z) hz_lt1
    rw [hs'.tsum_eq, one_div, ← Complex.cpow_neg, neg_neg]
  rw [localCofactor_def, h1, h2,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_summ hb_summ]
  congr 1 with m
  have hcoeff : ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) =
      ∑ kl ∈ Finset.antidiagonal m, f (p ^ kl.1) * Ring.multichoose (-α) kl.2 := by
    rw [ArithmeticFunction.selbergDelangeCofactor_def, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y ↦ f x * ArithmeticFunction.divisorPow (-α) y),
      Nat.divisors_prime_pow hp, Finset.sum_map]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ f (p ^ a) * Ring.multichoose (-α) b)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Finset.mem_range_succ_iff.mp hj
    simp only [Function.Embedding.coeFn_mk, Nat.pow_div hjm hp.pos,
      ArithmeticFunction.divisorPow_prime_pow (-α) hp]
  rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring

/-- For every prime $p$, `localCofactor α f p` is holomorphic on the right half-plane
$\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localCofactor {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) :
    DifferentiableOn ℂ (localCofactor α f p) {s : ℂ | 0 < s.re} := by
  intro s hs
  set σ₀ : ℝ := s.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hs
  let U : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ U := by change σ₀ < s.re; exact half_lt_self hs
  have hq : (p : ℝ) ^ (-σ₀) < 1 := prime_rpow_neg_lt_one hp hσ₀
  have hu_summ : Summable (fun m : ℕ ↦ Ring.multichoose (2 * k) m * ((p : ℝ) ^ (-σ₀)) ^ m) := by
    refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 2 * k)
      (x := (p : ℝ) ^ (-σ₀)) ?_).summable
    rw [abs_of_nonneg (by positivity)]; exact hq
  have hF_diff : ∀ m : ℕ, DifferentiableOn ℂ
      (fun w : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) *
        ((p : ℂ) ^ (-w)) ^ m) U := by
    intro m
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : Differentiable ℂ (fun w : ℂ ↦ (p : ℂ) ^ (-w)) := by
      have : (fun w : ℂ ↦ (p : ℂ) ^ (-w)) = fun w ↦ Complex.exp (Complex.log (p : ℂ) * (-w)) := by
        ext w; rw [Complex.cpow_def_of_ne_zero hp_ne]
      rw [this]; fun_prop
    exact ((h1.pow m).const_mul _).differentiableOn
  have hF_le : ∀ (m : ℕ) (w : ℂ), w ∈ U →
      ‖ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) * ((p : ℂ) ^ (-w)) ^ m‖ ≤
        Ring.multichoose (2 * k) m * ((p : ℝ) ^ (-σ₀)) ^ m := by
    intro m w hw
    rw [norm_mul, norm_pow, norm_prime_cpow_neg_eq hp w]
    have hg := norm_selbergDelangeCofactor_le_divisorPow hk hf hα (p ^ m)
    rw [ArithmeticFunction.divisorPow_prime_pow (2 * k) hp m] at hg
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hpow : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-σ₀) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [show σ₀ < w.re from hw])
    exact mul_le_mul hg (pow_le_pow_left₀ (by positivity) hpow m)
      (by positivity) (by
        rw [← ArithmeticFunction.divisorPow_prime_pow (2 * k) hp m]
        exact ArithmeticFunction.divisorPow_nonneg (by positivity) _)
  have hdiffU := Complex.differentiableOn_tsum_of_summable_norm hu_summ hF_diff hU_open hF_le
  have hcongr : Set.EqOn (localCofactor α f p)
      (fun w ↦ ∑' m : ℕ, ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) *
        ((p : ℂ) ^ (-w)) ^ m) U := fun w hw ↦
    localCofactor_eq_tsum_cofactor hk hf hα hp (hσ₀.trans hw)
  have hd_at : DifferentiableAt ℂ (localCofactor α f p) s :=
    (hdiffU.congr hcongr).differentiableAt (hU_open.mem_nhds hsU)
  exact hd_at.differentiableWithinAt

/-- Global upper bound on every local Euler co-factor:
$\|F_p(s)\| \le (1 - p^{-\mathrm{Re}(s)})^{-2k}$ for every prime $p$ and $\mathrm{Re}(s) > 0$. -/
theorem norm_localCofactor_le_rpow {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    ‖localCofactor α f p s‖ ≤ (1 - (p : ℝ) ^ (-s.re)) ^ (-(2 * k)) := by
  rw [localCofactor_eq_tsum_cofactor hk hf hα hp hs]
  have hq : (p : ℝ) ^ (-s.re) < 1 := prime_rpow_neg_lt_one hp hs
  have h1q : 0 < 1 - (p : ℝ) ^ (-s.re) := sub_pos.mpr hq
  have hhs := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 2 * k)
    (x := (p : ℝ) ^ (-s.re)) (by rw [abs_of_nonneg (by positivity)]; exact hq)
  have hle : ∀ m : ℕ,
      ‖ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) * ((p : ℂ) ^ (-s)) ^ m‖ ≤
        Ring.multichoose (2 * k) m * ((p : ℝ) ^ (-s.re)) ^ m := by
    intro m
    rw [norm_mul, norm_pow, norm_prime_cpow_neg_eq hp s]
    have hg := norm_selbergDelangeCofactor_le_divisorPow hk hf hα (p ^ m)
    rw [ArithmeticFunction.divisorPow_prime_pow (2 * k) hp m] at hg
    exact mul_le_mul_of_nonneg_right hg (by positivity)
  have hsumm_n : Summable (fun m : ℕ ↦
      ‖ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) * ((p : ℂ) ^ (-s)) ^ m‖) :=
    hhs.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc ‖∑' m : ℕ, ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) *
          ((p : ℂ) ^ (-s)) ^ m‖
    _ ≤ ∑' m : ℕ, ‖ArithmeticFunction.selbergDelangeCofactor α f (p ^ m) *
          ((p : ℂ) ^ (-s)) ^ m‖ := norm_tsum_le_tsum_norm hsumm_n
    _ ≤ ∑' m : ℕ, Ring.multichoose (2 * k) m * ((p : ℝ) ^ (-s.re)) ^ m :=
        hsumm_n.tsum_le_tsum hle hhs.summable
    _ = 1 / (1 - (p : ℝ) ^ (-s.re)) ^ (2 * k) := hhs.tsum_eq
    _ = (1 - (p : ℝ) ^ (-s.re)) ^ (-(2 * k)) := by
        rw [Real.rpow_neg h1q.le, one_div]

private lemma tsum_geom_tail_two {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑' m : ℕ, r ^ (m + 2) ≤ 2 * r ^ 2 := by
  have hr1 : r < 1 := lt_of_le_of_lt hr (by norm_num)
  have heq : (fun m : ℕ ↦ r ^ (m + 2)) = fun m ↦ r ^ 2 * r ^ m := by
    ext m; rw [pow_add, mul_comm]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 / 2 ≤ 1 - r := by linarith
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith [sq_nonneg r]

private lemma tsum_geom_tail_one {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ∑' m : ℕ, r ^ (m + 1) ≤ 2 * r := by
  have hr1 : r < 1 := lt_of_le_of_lt hr (by norm_num)
  have heq : (fun m : ℕ ↦ r ^ (m + 1)) = fun m ↦ r * r ^ m := by
    ext m; rw [pow_add, pow_one, mul_comm]
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hinv : (1 - r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

/-- Quadratic remainder bound for the local co-factor series: when
$(2k + 1) p^{-\mathrm{Re}(s)} \le 1/2$,
$\|F_p(s) - 1 - g_\alpha(f)(p)\,p^{-s}\| \le 2(2k + 1)^2 p^{-2\mathrm{Re}(s)}$. -/
theorem norm_localCofactor_sub_linear_le {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re)
    (hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 2) :
    ‖localCofactor α f p s - 1 -
        ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s)‖ ≤
      2 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
  set g := ArithmeticFunction.selbergDelangeCofactor α f
  set z : ℂ := (p : ℂ) ^ (-s)
  set r : ℝ := (2 * k + 1) * (p : ℝ) ^ (-s.re)
  have hr0 : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hterm_le : ∀ m : ℕ, ‖g (p ^ m) * z ^ m‖ ≤ r ^ m := by
    intro m
    rw [norm_mul, norm_pow, norm_prime_cpow_neg_eq hp s, mul_pow]
    have hg := norm_selbergDelangeCofactor_le_divisorPow hk hf hα (p ^ m)
    rw [ArithmeticFunction.divisorPow_prime_pow (2 * k) hp m] at hg
    have hmc := multichoose_le_add_one_pow (by positivity : (0 : ℝ) ≤ 2 * k) m
    exact mul_le_mul_of_nonneg_right (hg.trans hmc) (by positivity)
  have hsumm_n : Summable (fun m : ℕ ↦ ‖g (p ^ m) * z ^ m‖) :=
    (summable_geometric_of_lt_one hr0 hr_lt1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hsumm : Summable (fun m : ℕ ↦ g (p ^ m) * z ^ m) := hsumm_n.of_norm
  have hsplit : (∑' m : ℕ, g (p ^ m) * z ^ m) - 1 - g p * z =
      ∑' m : ℕ, g (p ^ (m + 2)) * z ^ (m + 2) := by
    have h0 := hsumm.tsum_eq_zero_add
    have h1 := (hsumm.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    have hg1 : g 1 = 1 := ArithmeticFunction.selbergDelangeCofactor_one hmul
    simp only [Function.comp_apply, zero_add, pow_zero, pow_one, mul_one, hg1] at h0 h1
    have hshift : (fun m : ℕ ↦ g (p ^ (m + 1 + 1)) * z ^ (m + 1 + 1)) =
        fun m ↦ g (p ^ (m + 2)) * z ^ (m + 2) := rfl
    rw [h0, h1, hshift]; ring
  rw [localCofactor_eq_tsum_cofactor hk hf hα hp hs, hsplit]
  have hsumm2_n : Summable (fun m : ℕ ↦ ‖g (p ^ (m + 2)) * z ^ (m + 2)‖) :=
    hsumm_n.comp_injective (add_left_injective 2)
  have hsumm2_r : Summable (fun m : ℕ ↦ r ^ (m + 2)) :=
    (summable_geometric_of_lt_one hr0 hr_lt1).comp_injective (add_left_injective 2)
  calc ‖∑' m : ℕ, g (p ^ (m + 2)) * z ^ (m + 2)‖
    _ ≤ ∑' m : ℕ, ‖g (p ^ (m + 2)) * z ^ (m + 2)‖ := norm_tsum_le_tsum_norm hsumm2_n
    _ ≤ ∑' m : ℕ, r ^ (m + 2) :=
        hsumm2_n.tsum_le_tsum (fun m ↦ hterm_le (m + 2)) hsumm2_r
    _ ≤ 2 * r ^ 2 := tsum_geom_tail_two hr0 hsmall
    _ = 2 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
        have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-(2 * s.re)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; push_cast; ring
        dsimp only [r]; rw [mul_pow, hsq]; ring

/-- Linear perturbation bound for the local co-factor: when
$(2k + 1) p^{-\mathrm{Re}(s)} \le 1/2$,
$\|F_p(s) - 1\| \le 2(2k + 1) p^{-\mathrm{Re}(s)}$. -/
theorem norm_localCofactor_sub_one_le {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re)
    (hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 2) :
    ‖localCofactor α f p s - 1‖ ≤ 2 * (2 * k + 1) * (p : ℝ) ^ (-s.re) := by
  set g := ArithmeticFunction.selbergDelangeCofactor α f
  set z : ℂ := (p : ℂ) ^ (-s)
  set r : ℝ := (2 * k + 1) * (p : ℝ) ^ (-s.re)
  have hr0 : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hterm_le : ∀ m : ℕ, ‖g (p ^ m) * z ^ m‖ ≤ r ^ m := by
    intro m
    rw [norm_mul, norm_pow, norm_prime_cpow_neg_eq hp s, mul_pow]
    have hg := norm_selbergDelangeCofactor_le_divisorPow hk hf hα (p ^ m)
    rw [ArithmeticFunction.divisorPow_prime_pow (2 * k) hp m] at hg
    have hmc := multichoose_le_add_one_pow (by positivity : (0 : ℝ) ≤ 2 * k) m
    exact mul_le_mul_of_nonneg_right (hg.trans hmc) (by positivity)
  have hsumm_n : Summable (fun m : ℕ ↦ ‖g (p ^ m) * z ^ m‖) :=
    (summable_geometric_of_lt_one hr0 hr_lt1).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have hsumm : Summable (fun m : ℕ ↦ g (p ^ m) * z ^ m) := hsumm_n.of_norm
  have hsplit : (∑' m : ℕ, g (p ^ m) * z ^ m) - 1 =
      ∑' m : ℕ, g (p ^ (m + 1)) * z ^ (m + 1) := by
    have h0 := hsumm.tsum_eq_zero_add
    have hg1 : g 1 = 1 := ArithmeticFunction.selbergDelangeCofactor_one hmul
    simp only [pow_zero, mul_one, hg1] at h0
    rw [h0]; ring
  rw [localCofactor_eq_tsum_cofactor hk hf hα hp hs, hsplit]
  have hsumm1_n : Summable (fun m : ℕ ↦ ‖g (p ^ (m + 1)) * z ^ (m + 1)‖) :=
    hsumm_n.comp_injective (add_left_injective 1)
  have hsumm1_r : Summable (fun m : ℕ ↦ r ^ (m + 1)) :=
    (summable_geometric_of_lt_one hr0 hr_lt1).comp_injective (add_left_injective 1)
  calc ‖∑' m : ℕ, g (p ^ (m + 1)) * z ^ (m + 1)‖
    _ ≤ ∑' m : ℕ, ‖g (p ^ (m + 1)) * z ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsumm1_n
    _ ≤ ∑' m : ℕ, r ^ (m + 1) :=
        hsumm1_n.tsum_le_tsum (fun m ↦ hterm_le (m + 1)) hsumm1_r
    _ ≤ 2 * r := tsum_geom_tail_one hr0 hsmall
    _ = 2 * (2 * k + 1) * (p : ℝ) ^ (-s.re) := by dsimp only [r]; ring

/-! ### Logarithmic Remainder of Local Euler Co-Factors -/

/-- Logarithmic remainder of the local Euler co-factor at prime $p$:
$R_p(s) = \log F_p(s) - g_\alpha(f)(p) p^{-s}$. -/
noncomputable def localCofactorLogRem (α : ℂ) (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  Complex.log (localCofactor α f p s) -
    ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s)

/-- Exponential reconstruction identity:
$\exp(g_\alpha(f)(p) p^{-s} + R_p(s)) = F_p(s)$ whenever $\|F_p(s) - 1\| \le 1/2$. -/
theorem exp_add_localCofactorLogRem {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re)
    (hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4) :
    Complex.exp (ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s) +
      localCofactorLogRem α f p s) = localCofactor α f p s := by
  have h12 : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by linarith
  have hsub := norm_localCofactor_sub_one_le hk hmul hf hα hp hs h12
  have hne : localCofactor α f p s ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hsub
    linarith
  rw [localCofactorLogRem, add_sub_cancel, Complex.exp_log hne]

/-- Quadratic bound for the logarithmic remainder: when
$(2k + 1) p^{-\mathrm{Re}(s)} \le 1/4$,
$\|R_p(s)\| \le 6 (2k + 1)^2 p^{-2\mathrm{Re}(s)}$. -/
theorem norm_localCofactorLogRem_le {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re)
    (hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4) :
    ‖localCofactorLogRem α f p s‖ ≤ 6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
  set w : ℂ := localCofactor α f p s - 1
  have h12 : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by linarith
  have hw_le : ‖w‖ ≤ 2 * (2 * k + 1) * (p : ℝ) ^ (-s.re) :=
    norm_localCofactor_sub_one_le hk hmul hf hα hp hs h12
  have hw_half : ‖w‖ ≤ 1 / 2 := by linarith
  have hw_lt1 : ‖w‖ < 1 := lt_of_le_of_lt hw_half (by norm_num)
  have hlog_bd := Complex.norm_log_one_add_sub_self_le hw_lt1
  have hlin := norm_localCofactor_sub_linear_le hk hmul hf hα hp hs h12
  have hsplit : localCofactorLogRem α f p s =
      (Complex.log (1 + w) - w) +
        (localCofactor α f p s - 1 -
          ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s)) := by
    rw [localCofactorLogRem]; dsimp only [w]; ring_nf
  have hinv_le : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ((p : ℝ) ^ (-s.re)) ^ 2 = (p : ℝ) ^ (-(2 * s.re)) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; push_cast; ring
  have hw2_le : ‖w‖ ^ 2 ≤ 4 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
    calc ‖w‖ ^ 2 ≤ (2 * (2 * k + 1) * (p : ℝ) ^ (-s.re)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) hw_le 2
      _ = 4 * (2 * k + 1) ^ 2 * ((p : ℝ) ^ (-s.re)) ^ 2 := by ring
      _ = 4 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by rw [hsq]
  have hterm1 : ‖Complex.log (1 + w) - w‖ ≤ 4 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by
    calc ‖Complex.log (1 + w) - w‖
      _ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := hlog_bd
      _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖w‖ ^ 2 := by ring
      _ ≤ 4 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := hw2_le
  rw [hsplit]
  calc ‖(Complex.log (1 + w) - w) +
          (localCofactor α f p s - 1 -
            ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s))‖
    _ ≤ ‖Complex.log (1 + w) - w‖ +
        ‖localCofactor α f p s - 1 -
          ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ 4 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) +
        2 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := add_le_add hterm1 hlin
    _ = 6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(2 * s.re)) := by ring

/-- When $p \ge (4(2k + 1))^2$, the logarithmic remainder `localCofactorLogRem α f p` is
holomorphic on $\{s \in \mathbb{C} \mid 1/2 < \mathrm{Re}(s)\}$. -/
theorem differentiableOn_localCofactorLogRem {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime)
    (hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ)) :
    DifferentiableOn ℂ (localCofactorLogRem α f p) {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  have hF_diff : DifferentiableOn ℂ (localCofactor α f p) {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    (differentiableOn_localCofactor hk hf hα hp).mono fun s hs ↦
      lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs
  have hlin_diff : DifferentiableOn ℂ
      (fun s : ℂ ↦ ArithmeticFunction.selbergDelangeCofactor α f p * (p : ℂ) ^ (-s))
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h1 : Differentiable ℂ (fun s : ℂ ↦ (p : ℂ) ^ (-s)) := by
      have : (fun s : ℂ ↦ (p : ℂ) ^ (-s)) = fun s ↦ Complex.exp (Complex.log (p : ℂ) * (-s)) := by
        ext s; rw [Complex.cpow_def_of_ne_zero hp_ne]
      rw [this]; fun_prop
    exact (h1.const_mul _).differentiableOn
  have hlog_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.log (localCofactor α f p s))
      {s : ℂ | (1 / 2 : ℝ) < s.re} := by
    intro s hs
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hps_le : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [show (1 / 2 : ℝ) < s.re from hs])
    have hsqrt_ge : 4 * (2 * k + 1) ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (2 * k + 1))]
      exact Real.sqrt_le_sqrt hp_large
    have hp_half : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hsmall : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ 1 / 4 := by
      have h1 : (2 * k + 1) * (p : ℝ) ^ (-s.re) ≤ (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ := by
        rw [← hp_half]; gcongr
      have h2 : (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))]
        linarith
      exact h1.trans h2
    have hsub := norm_localCofactor_sub_one_le hk hmul hf hα hp
      (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs) (by linarith)
    have hre_pos : 0 < (localCofactor α f p s).re := by
      have habs := Complex.abs_re_le_norm (localCofactor α f p s - 1)
      rw [Complex.sub_re, Complex.one_re] at habs
      have h1 : |((localCofactor α f p s).re - 1)| ≤ 1 / 2 := habs.trans (by linarith)
      linarith [(abs_le.mp h1).1]
    have hslit : localCofactor α f p s ∈ Complex.slitPlane := Or.inl hre_pos
    exact (Complex.differentiableAt_log hslit).comp_differentiableWithinAt s (hF_diff s hs)
  exact hlog_diff.sub hlin_diff

/-- Cauchy derivative estimate for the logarithmic remainder: when $p \ge (4(2k + 1))^2$ and
$\mathrm{Re}(s) \ge 3/4$,
$\|R_p^{(b)}(s)\| \le b! \cdot 8^b \cdot 6(2k + 1)^2 p^{-5/4}$. -/
theorem norm_iteratedDeriv_localCofactorLogRem_le {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {p : ℕ} (hp : p.Prime)
    (hp_large : (4 * (2 * k + 1)) ^ 2 ≤ (p : ℝ))
    {s : ℂ} (hs : (3 / 4 : ℝ) ≤ s.re) (b : ℕ) :
    ‖iteratedDeriv b (localCofactorLogRem α f p) s‖ ≤
      (b.factorial : ℝ) * 8 ^ b * (6 * (2 * k + 1) ^ 2) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hR : (0 : ℝ) < 1 / 8 := by norm_num
  have hsub : Metric.closedBall s (1 / 8) ⊆ {w : ℂ | (1 / 2 : ℝ) < w.re} := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (w - s)).trans hw)).1
    rw [Complex.sub_re] at hre
    change (1 / 2 : ℝ) < w.re
    linarith
  have hdiff_open : DifferentiableOn ℂ (localCofactorLogRem α f p) (Metric.closedBall s (1 / 8)) :=
    (differentiableOn_localCofactorLogRem hk hmul hf hα hp hp_large).mono hsub
  have hdiff_cl : DiffContOnCl ℂ (localCofactorLogRem α f p) (Metric.ball s (1 / 8)) :=
    ⟨hdiff_open.mono Metric.ball_subset_closedBall,
      by rw [closure_ball s hR.ne']; exact hdiff_open.continuousOn⟩
  have hC : ∀ w ∈ Metric.sphere s (1 / 8),
      ‖localCofactorLogRem α f p w‖ ≤ 6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro w hw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hre_sub := (abs_le.mp ((Complex.abs_re_le_norm (w - s)).trans hw.le)).1
    rw [Complex.sub_re] at hre_sub
    have hw_re : (5 / 8 : ℝ) ≤ w.re := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hsqrt_ge : 4 * (2 * k + 1) ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 * (2 * k + 1))]
      exact Real.sqrt_le_sqrt hp_large
    have hp_half : (p : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (p : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    have hsmall : (2 * k + 1) * (p : ℝ) ^ (-w.re) ≤ 1 / 4 := by
      have h1 : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h2 : (2 * k + 1) * (Real.sqrt (p : ℝ))⁻¹ ≤ 1 / 4 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))]
        linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (hp_half ▸ h2)
    have hbd := norm_localCofactorLogRem_le hk hmul hf hα hp (by linarith) hsmall
    refine hbd.trans ?_
    have hexp : (p : ℝ) ^ (-(2 * w.re)) ≤ (p : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    gcongr
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le b hR hdiff_cl hC
  refine hcauchy.trans ?_
  have hdiv : (b.factorial : ℝ) * (6 * (2 * k + 1) ^ 2 * (p : ℝ) ^ (-(5 / 4 : ℝ))) /
      (1 / 8 : ℝ) ^ b =
      (b.factorial : ℝ) * 8 ^ b * (6 * (2 * k + 1) ^ 2) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [one_div, inv_pow, div_inv_eq_mul]; ring
  exact le_of_eq hdiv

/-! ### Smooth Co-Factor Truncation and Dirichlet Series Identity -/

/-- Smooth truncation of an arithmetic function $g$ to $X$-smooth integers:
`gSmooth g X n = g n` if every prime factor $p \mid n$ satisfies $p \le X$, and $0$ otherwise. -/
noncomputable def gSmooth (g : ArithmeticFunction ℂ) (X : ℝ) : ArithmeticFunction ℂ where
  toFun n := if ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X then g n else 0
  map_zero' := by simp

/-- Smoothly truncated approximation `fTrunc f α X = gSmooth (selbergDelangeCofactor α f) X * τ_α`
to the multiplicative function $f$. -/
noncomputable def fTrunc (f : ArithmeticFunction ℂ) (α : ℂ) (X : ℝ) : ArithmeticFunction ℂ :=
  gSmooth (ArithmeticFunction.selbergDelangeCofactor α f) X * ArithmeticFunction.divisorPow α

/-- On $n \le X$, the smooth truncation `fTrunc f α X` agrees identically with $f$. -/
theorem fTrunc_eq_of_le (f : ArithmeticFunction ℂ) (α : ℂ) {X : ℝ} {n : ℕ}
    (hn : (n : ℝ) ≤ X) : fTrunc f α X n = f n := by
  have hrec := ArithmeticFunction.selbergDelangeCofactor_mul_divisorPow α f
  conv_rhs => rw [← hrec]
  rw [fTrunc, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  have hmul := (Nat.mem_divisorsAntidiagonal.mp hxy).1
  have hn0 : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hxy).2
  have hx0 : xy.1 ≠ 0 := left_ne_zero_of_mul (hmul.symm ▸ hn0)
  have hx_le : xy.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨xy.2, hmul.symm⟩
  have hsmooth : ∀ p ∈ xy.1.primeFactors, (p : ℝ) ≤ X := by
    intro p hp
    have hp_le : p ≤ xy.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.cast_le.mpr (hp_le.trans hx_le)).trans hn
  have hg_eq : gSmooth (ArithmeticFunction.selbergDelangeCofactor α f) X xy.1 =
      ArithmeticFunction.selbergDelangeCofactor α f xy.1 := by
    change (if ∀ p ∈ xy.1.primeFactors, (p : ℝ) ≤ X then
      ArithmeticFunction.selbergDelangeCofactor α f xy.1 else 0) = _
    split_ifs
    rfl
  rw [hg_eq]

/-- Divisor-power domination of the smooth truncation:
$\|\mathrm{fTrunc}(f, \alpha, X)(n)\| \le \tau_{3k}(n)$ for all $n \in \mathbb{N}$. -/
theorem norm_fTrunc_le {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) (X : ℝ) (n : ℕ) :
    ‖fTrunc f α X n‖ ≤ ArithmeticFunction.divisorPow (3 * k) n := by
  rw [fTrunc, ArithmeticFunction.mul_apply]
  calc ‖∑ xy ∈ n.divisorsAntidiagonal,
          gSmooth (ArithmeticFunction.selbergDelangeCofactor α f) X xy.1 *
            ArithmeticFunction.divisorPow α xy.2‖
    _ ≤ ∑ xy ∈ n.divisorsAntidiagonal,
        ‖gSmooth (ArithmeticFunction.selbergDelangeCofactor α f) X xy.1 *
          ArithmeticFunction.divisorPow α xy.2‖ := norm_sum_le _ _
    _ ≤ ∑ xy ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.divisorPow (2 * k) xy.1 *
          ArithmeticFunction.divisorPow k xy.2 := by
        refine Finset.sum_le_sum fun xy _ ↦ ?_
        rw [norm_mul]
        have h1 : ‖gSmooth (ArithmeticFunction.selbergDelangeCofactor α f) X xy.1‖ ≤
            ArithmeticFunction.divisorPow (2 * k) xy.1 := by
          dsimp only [gSmooth, ArithmeticFunction.coe_mk]
          split_ifs
          · exact norm_selbergDelangeCofactor_le_divisorPow hk hf hα xy.1
          · rw [norm_zero]; exact ArithmeticFunction.divisorPow_nonneg (by positivity) _
        have h2 : ‖ArithmeticFunction.divisorPow α xy.2‖ ≤
            ArithmeticFunction.divisorPow k xy.2 :=
          (ArithmeticFunction.norm_divisorPow_le α xy.2).trans
            (ArithmeticFunction.divisorPow_mono_left (norm_nonneg α) hα xy.2)
        exact mul_le_mul h1 h2 (norm_nonneg _)
          (ArithmeticFunction.divisorPow_nonneg (by positivity) _)
    _ = (ArithmeticFunction.divisorPow (2 * k) * ArithmeticFunction.divisorPow k) n :=
        (ArithmeticFunction.mul_apply (f := ArithmeticFunction.divisorPow (2 * k))
          (g := ArithmeticFunction.divisorPow k) (n := n)).symm
    _ = ArithmeticFunction.divisorPow (3 * k) n := by
        rw [ArithmeticFunction.divisorPow_mul, show 2 * k + k = 3 * k by ring]

/-- Absolute convergence of $L(\mathrm{fTrunc}(f, \alpha, X), s)$ on $\mathrm{Re}(s) > 1$. -/
theorem LSeriesSummable_fTrunc {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ}
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) (X : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fTrunc f α X ·) s := by
  have hdom := (ArithmeticFunction.LSeriesSummable_divisorPow ((3 * k : ℝ) : ℂ) hs).norm
  rw [LSeriesSummable, ← summable_norm_iff]
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · exact le_rfl
  · rw [← ArithmeticFunction.ofReal_divisorPow, Complex.norm_real,
      Real.norm_of_nonneg (ArithmeticFunction.divisorPow_nonneg (by positivity) n)]
    exact div_le_div_of_nonneg_right (norm_fTrunc_le hk hf hα X n) (by positivity)

/-- Factorization of the truncated Dirichlet series on $\mathrm{Re}(s) > 1$:
$L(\mathrm{fTrunc}(f, \alpha, X), s) =
\left(\prod_{p \le X} F_p(s)\right) \zeta(s)^\alpha$. -/
theorem LSeries_fTrunc_eq_mul_riemannZetaPow {k : ℝ} (hk : 0 < k)
    {f : ArithmeticFunction ℂ} {α : ℂ} (hmul : f.IsMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ ArithmeticFunction.divisorPow k n)
    (hα : ‖α‖ ≤ k) {X : ℝ} (hX : 0 ≤ X) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fTrunc f α X ·) s =
      (∏ p ∈ Nat.primesLE ⌊X⌋₊, localCofactor α f p s) * Complex.riemannZetaPow α s := by
  set g := ArithmeticFunction.selbergDelangeCofactor α f
  have hg_mul : g.IsMultiplicative := hmul.selbergDelangeCofactor α
  have hgs_summ : LSeriesSummable (gSmooth g X ·) s := by
    have hdom := (ArithmeticFunction.LSeriesSummable_divisorPow ((2 * k : ℝ) : ℂ) hs).norm
    rw [LSeriesSummable, ← summable_norm_iff]
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs
    · exact le_rfl
    · rw [← ArithmeticFunction.ofReal_divisorPow, Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.divisorPow_nonneg (by positivity) n)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [gSmooth, ArithmeticFunction.coe_mk]
      split_ifs
      · exact norm_selbergDelangeCofactor_le_divisorPow hk hf hα n
      · rw [norm_zero]; exact ArithmeticFunction.divisorPow_nonneg (by positivity) n
  have htau_summ : LSeriesSummable (ArithmeticFunction.divisorPow α ·) s :=
    ArithmeticFunction.LSeriesSummable_divisorPow α hs
  rw [fTrunc, ArithmeticFunction.LSeries_mul' hgs_summ htau_summ,
    ArithmeticFunction.LSeries_divisorPow_eq_riemannZetaPow α hs]
  congr 1
  -- Show `LSeries (gSmooth g X ·) s = ∏ p ∈ Nat.primesLE ⌊X⌋₊, localCofactor α f p s`
  set N : ℕ := ⌊X⌋₊ + 1
  let h : ℕ → ℂ := LSeries.term (g ·) s
  have hh₁ : h 1 = 1 := by
    simp only [h, LSeries.term_of_ne_zero one_ne_zero, Nat.cast_one, Complex.one_cpow, div_one]
    exact ArithmeticFunction.selbergDelangeCofactor_one hmul
  have hhmul : ∀ {m n : ℕ}, m.Coprime n → h (m * n) = h m * h n := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [h]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [h]
    simp only [h, LSeries.term_of_ne_zero (mul_ne_zero hm0 hn0), LSeries.term_of_ne_zero hm0,
      LSeries.term_of_ne_zero hn0, hg_mul.map_mul_of_coprime hmn, Nat.cast_mul]
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg s, div_mul_div_comm]
  have hhloc : ∀ {p : ℕ}, p.Prime → Summable (fun r : ℕ ↦ ‖h (p ^ r)‖) := by
    intro p hp
    have hq : (p : ℝ) ^ (-s.re) < 1 := prime_rpow_neg_lt_one hp (lt_trans zero_lt_one hs)
    have hdom := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 2 * k)
      (x := (p : ℝ) ^ (-s.re)) (by rw [abs_of_nonneg (by positivity)]; exact hq)).summable
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun r ↦ ?_
    rw [show ‖h (p ^ r)‖ = ‖g (p ^ r)‖ * ((p : ℝ) ^ (-s.re)) ^ r by
      simp only [h, LSeries.term_of_ne_zero (pow_ne_zero r hp.ne_zero), norm_div, Nat.cast_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_pow]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos (Nat.cast_pos.mpr hp.pos) r),
        Real.rpow_neg (Nat.cast_nonneg p), inv_pow, div_eq_mul_inv]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]]
    have hg_bd := norm_selbergDelangeCofactor_le_divisorPow hk hf hα (p ^ r)
    rw [ArithmeticFunction.divisorPow_prime_pow (2 * k) hp r] at hg_bd
    exact mul_le_mul_of_nonneg_right hg_bd (by positivity)
  obtain ⟨_, hs_has⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum hh₁ hhmul hhloc N
  have hsmooth_eq : LSeries (gSmooth g X ·) s = ∑' n : N.smoothNumbers, h n := by
    rw [LSeries, tsum_subtype]
    congr 1 with n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [h, Nat.mem_smoothNumbers]
    · by_cases hmem : n ∈ N.smoothNumbers
      · have hall : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X := by
          intro p hp
          have hplt : p < N :=
            (Nat.mem_smoothNumbers.mp hmem).2 p
              (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
          have hple : p ≤ ⌊X⌋₊ := Nat.lt_succ_iff.mp hplt
          exact (Nat.cast_le.mpr hple).trans (Nat.floor_le hX)
        have hgs : gSmooth g X n = g n := by
          change (if ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X then g n else 0) = g n
          split_ifs
          rfl
        simp only [h, Set.indicator_of_mem hmem, LSeries.term_of_ne_zero hn0, hgs]
      · have hnot : ¬ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X := by
          intro hall
          apply hmem
          rw [Nat.mem_smoothNumbers]
          refine ⟨hn0, fun p hp ↦ ?_⟩
          exact Nat.lt_succ_of_le (Nat.le_floor
            (hall p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)))
        have hgs : gSmooth g X n = 0 := by
          change (if ∀ p ∈ n.primeFactors, (p : ℝ) ≤ X then g n else 0) = 0
          split_ifs
          rfl
        simp only [h, Set.indicator_of_notMem hmem, LSeries.term_of_ne_zero hn0, hgs, zero_div]
  rw [hsmooth_eq, hs_has.tsum_eq]
  have hprimes_eq : N.primesBelow = Nat.primesLE ⌊X⌋₊ := by
    ext p; simp [N, Nat.mem_primesBelow, Nat.primesLE]
  rw [hprimes_eq]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  rw [localCofactor_eq_tsum_cofactor hk hf hα hp_prime (lt_trans zero_lt_one hs)]
  congr 1 with r
  simp only [h, LSeries.term_of_ne_zero (pow_ne_zero r hp_prime.ne_zero), Nat.cast_pow,
    div_eq_mul_inv]
  congr 1
  rw [← Complex.cpow_neg, ← Complex.cpow_nat_mul, ← Complex.natCast_cpow_natCast_mul]

/-! ### Prime-Sum Estimates and Discrete Abel Summation -/

/-- Mertens-type upper bound $\sum_{p \le N} (\log p) / p \le C \log N$ for all $N \ge 2$. -/
theorem exists_sum_primesLE_log_div_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤ C * Real.log (N : ℝ) := by
  obtain ⟨C₀, hC₀, htheta⟩ := exists_abs_theta_sub_le 1 zero_lt_one
  have htheta_le : ∀ y : ℝ, 2 ≤ y → Chebyshev.theta y ≤ (1 + C₀ / Real.log 2) * y := by
    intro y hy
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogy : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two hy
    have h1 := (abs_le.mp (htheta y hy)).2
    have hdiv : C₀ * y / Real.log y ≤ C₀ * y / Real.log 2 := by
      rw [Real.rpow_one] at h1
      exact div_le_div_of_nonneg_left (by positivity) hlog2 hlogy
    rw [Real.rpow_one] at h1
    nlinarith [show C₀ * y / Real.log 2 = (C₀ / Real.log 2) * y by ring]
  set K : ℝ := 1 + C₀ / Real.log 2
  have hK : 0 < K := by positivity
  refine ⟨4 * K / Real.log 2, by positivity, fun N hN ↦ ?_⟩
  -- Dyadic decomposition: cover `primesLE N` by `2 ^ m ≤ p < 2 ^ (m + 1)` for `m < Nat.log 2 N + 1`
  set M : ℕ := Nat.log 2 N + 1
  have hN_lt : N < 2 ^ M := Nat.lt_pow_succ_log_self one_lt_two N
  have hsum_le : ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ m ∈ Finset.range M,
        ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)),
          Real.log (p : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
      · intro p hp
        rw [Finset.mem_biUnion]
        have hp_pos : 0 < p := (Nat.mem_primesLE.mp hp).2.pos
        have hp_le : p ≤ N := (Nat.mem_primesLE.mp hp).1
        refine ⟨Nat.log 2 p, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩⟩
        · exact Nat.lt_succ_of_le (Nat.log_mono_right hp_le)
        · exact Nat.pow_log_le_self 2 hp_pos.ne'
        · exact Nat.lt_pow_succ_log_self one_lt_two p
      · obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp').1).2.two_le
        exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpa hpb
      have ha := (Finset.mem_filter.mp hpa).2
      have hb := (Finset.mem_filter.mp hpb).2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  have hblock : ∀ m ∈ Finset.range M,
      ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)),
        Real.log (p : ℝ) / (p : ℝ) ≤ 2 * K := by
    intro m _
    have h2m_pos : (0 : ℝ) < ((2 : ℝ) ^ m) := by positivity
    calc ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)),
            Real.log (p : ℝ) / (p : ℝ)
      _ ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p ↦ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)),
            Real.log (p : ℝ) / (2 : ℝ) ^ m := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_mem := Finset.mem_filter.mp hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.mem_primesLE.mp hp_mem.1).2.two_le
          have hge : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast hp_mem.2.1
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) h2m_pos hge
      _ = (∑ p ∈ (Nat.primesLE N).filter (fun p ↦ 2 ^ m ≤ p ∧ p < 2 ^ (m + 1)),
            Real.log (p : ℝ)) / (2 : ℝ) ^ m := (Finset.sum_div _ _ _).symm
      _ ≤ Chebyshev.theta ((2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ m := by
          refine div_le_div_of_nonneg_right ?_ h2m_pos.le
          rw [Chebyshev.theta]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ ↦ ?_
          · intro p hp
            have hp_mem := Finset.mem_filter.mp hp
            have hp_pr := (Nat.mem_primesLE.mp hp_mem.1).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_Ioc.mpr ⟨hp_pr.pos, ?_⟩, hp_pr⟩
            have hle : p ≤ 2 ^ (m + 1) := hp_mem.2.2.le
            have hfl : ⌊(2 : ℝ) ^ (m + 1)⌋₊ = 2 ^ (m + 1) := by
              rw [show (2 : ℝ) ^ (m + 1) = ((2 ^ (m + 1) : ℕ) : ℝ) by push_cast; rfl,
                Nat.floor_natCast]
            rw [hfl]; exact hle
          · have hp_pr := (Finset.mem_filter.mp hp).2
            exact Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
      _ ≤ (K * (2 : ℝ) ^ (m + 1)) / (2 : ℝ) ^ m := by
          have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
            have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ one_le_two (Nat.succ_pos m)
            simpa using this
          exact div_le_div_of_nonneg_right (htheta_le _ h2ge) h2m_pos.le
      _ = 2 * K := by rw [pow_succ]; field_simp [h2m_pos.ne']
  have hM_le : (M : ℝ) ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogN : Real.log 2 ≤ Real.log (N : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hN)
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have h1 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have h2 : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr h1
    have h3 : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN
    have hmul : 2 * Real.log (N : ℝ) / Real.log 2 = 2 * (Real.log (N : ℝ) / Real.log 2) := by ring
    dsimp only [M]; push_cast; linarith
  calc ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)
    _ ≤ ∑ m ∈ Finset.range M, (2 * K) := hsum_le.trans (Finset.sum_le_sum hblock)
    _ = (M : ℝ) * (2 * K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * Real.log (N : ℝ) / Real.log 2) * (2 * K) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = (4 * K / Real.log 2) * Real.log (N : ℝ) := by ring

/-- Combining the prime-sum asymptotic for $f$ with the quantitative Prime Number Theorem
(`PaperLib.exists_abs_theta_sub_le`), the co-factor $g_\alpha(f)$ satisfies
$\|\sum_{p \le y} g_\alpha(f)(p) \log p\| \le B_1 y / (\log y)^{A_0}$ for all $y \ge Q$. -/
theorem exists_cofactor_prime_log_sum_bound {k A₀ B_prime : ℝ} (hk : 0 < k) (hA₀ : 0 < A₀)
    (hB : 0 < B_prime) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ {Q : ℝ}, 2 < Q →
      ∀ (f : ArithmeticFunction ℂ) (α : ℂ),
        f.IsMultiplicative → ‖α‖ ≤ k →
        (∀ y : ℝ, Q ≤ y →
          ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ ≤
            B_prime * y / (Real.log y) ^ A₀) →
        ∀ y : ℝ, Q ≤ y →
          ‖∑ p ∈ Nat.primesLE ⌊y⌋₊,
              ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ)‖ ≤
            B₁ * y / (Real.log y) ^ A₀ := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := exists_abs_theta_sub_le A₀ hA₀
  refine ⟨B_prime + k * C_pnt, by positivity, fun {Q} hQ f α hmul hα hprime y hy ↦ ?_⟩
  have hy2 : 2 ≤ y := le_of_lt (hQ.trans_le hy)
  have htheta_eq : ∑ p ∈ Nat.primesLE ⌊y⌋₊, (Real.log (p : ℝ) : ℂ) = (Chebyshev.theta y : ℂ) := by
    rw [Chebyshev.theta, Complex.ofReal_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨fun ⟨hle, hp⟩ ↦ ⟨⟨hp.pos, hle⟩, hp⟩, fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩⟩
  have hsum_eq : ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ) =
      ((∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)) -
        α * ((Chebyshev.theta y - y : ℝ) : ℂ) := by
    have hcongr : ∑ p ∈ Nat.primesLE ⌊y⌋₊,
        ArithmeticFunction.selbergDelangeCofactor α f p * (Real.log p : ℂ) =
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) -
        α * ∑ p ∈ Nat.primesLE ⌊y⌋₊, (Real.log p : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ArithmeticFunction.selbergDelangeCofactor_prime hmul (Nat.mem_primesLE.mp hp).2]
      ring
    rw [hcongr, htheta_eq, Complex.ofReal_sub]
    ring
  rw [hsum_eq]
  have h1 := hprime y hy
  have h2 : ‖α * ((Chebyshev.theta y - y : ℝ) : ℂ)‖ ≤ k * C_pnt * y / (Real.log y) ^ A₀ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖α‖ * |Chebyshev.theta y - y|
      _ ≤ k * (C_pnt * y / (Real.log y) ^ A₀) :=
          mul_le_mul hα (hpnt y hy2) (abs_nonneg _) hk.le
      _ = k * C_pnt * y / (Real.log y) ^ A₀ := by ring
  calc ‖((∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)) -
          α * ((Chebyshev.theta y - y : ℝ) : ℂ)‖
    _ ≤ ‖(∑ p ∈ Nat.primesLE ⌊y⌋₊, f p * (Real.log p : ℂ)) - α * (y : ℂ)‖ +
        ‖α * ((Chebyshev.theta y - y : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ B_prime * y / (Real.log y) ^ A₀ + k * C_pnt * y / (Real.log y) ^ A₀ := add_le_add h1 h2
    _ = (B_prime + k * C_pnt) * y / (Real.log y) ^ A₀ := by ring

private lemma abel_sum_Ioc {E : ℕ → ℂ} {φ : ℕ → ℂ} {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    ∑ n ∈ Finset.Ioc N₁ N₂, (E n - E (n - 1)) * φ n =
      E N₂ * φ N₂ - E N₁ * φ (N₁ + 1) -
        ∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n) := by
  induction N₂, hN using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc N₁ (N₁ + 1) = {N₁ + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, Nat.add_sub_cancel]
    ring
  | succ m hm ih =>
    have hIoc : Finset.Ioc N₁ (m + 1) = insert (m + 1) (Finset.Ioc N₁ m) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Ioc N₁ m := by simp
    have hIco : Finset.Ico (N₁ + 1) (m + 1) = insert m (Finset.Ico (N₁ + 1) m) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Ico (N₁ + 1) m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, hIco, Finset.sum_insert hnot2, Nat.add_sub_cancel]
    ring

private lemma norm_sub_cpow_log_le {b : ℕ} {s : ℂ} (hs_re : (1 / 2 : ℝ) ≤ s.re)
    {n : ℕ} (hn : 3 ≤ n) :
    ‖((Real.log ((n + 1 : ℕ) : ℝ)) ^ b / Real.log ((n + 1 : ℕ) : ℝ) : ℝ) *
        ((n + 1 : ℕ) : ℂ) ^ (-s) -
      ((Real.log (n : ℝ)) ^ b / Real.log (n : ℝ) : ℝ) * (n : ℂ) ^ (-s)‖ ≤
      ((b : ℝ) + 1 + ‖s‖) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b *
        (n : ℝ) ^ (-s.re - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_ge : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) := (Real.exp_one_lt_d9.le).trans (by linarith)
    exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h1
  let ψ : ℝ → ℂ := fun t ↦ ((Real.log t) ^ ((b : ℝ) - 1) : ℝ) * (t : ℂ) ^ (-s)
  have hψ_val : ∀ m : ℕ, 3 ≤ m →
      ψ (m : ℝ) = ((Real.log (m : ℝ)) ^ b / Real.log (m : ℝ) : ℝ) * (m : ℂ) ^ (-s) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ Real.log (m : ℝ) := by
      have h1 : Real.exp 1 ≤ (m : ℝ) := (Real.exp_one_lt_d9.le).trans (by
        have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith)
      exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h1
    have hlog0 : 0 < Real.log (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
    dsimp only [ψ]
    congr 1
    rw [Real.rpow_sub hlog0, Real.rpow_natCast, Real.rpow_one]
  rw [← hψ_val (n + 1) (by omega), ← hψ_val n hn]
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt ψ
        (((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (-s) +
          (((Real.log t) ^ ((b : ℝ) - 1) : ℝ) : ℂ) * ((-s) * (t : ℂ) ^ (-s - 1))) t := by
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := hn1_ge.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlogt1 : (1 : ℝ) ≤ Real.log t := hlogn_ge1.trans (Real.log_le_log hn_pos ht.1)
    have hlogt0 : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlogt1
    have hd1 : HasDerivAt (fun u : ℝ ↦ (Real.log u) ^ ((b : ℝ) - 1))
        (((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 1 - 1) * t⁻¹) t :=
      ((Real.hasDerivAt_log ht0.ne').rpow_const (Or.inl hlogt0.ne')).congr_deriv (by ring)
    have hd1c : HasDerivAt (fun u : ℝ ↦ (((Real.log u) ^ ((b : ℝ) - 1) : ℝ) : ℂ))
        (((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ)) t := by
      have h := hd1.ofReal_comp
      rwa [show (b : ℝ) - 1 - 1 = (b : ℝ) - 2 by ring] at h
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
      have h1 : HasDerivAt (fun u : ℂ ↦ u ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (Or.inl (by simp [ht0]))
      simpa using h1.comp_ofReal
    exact hd1c.mul hd2
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖(((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (-s) +
          (((Real.log t) ^ ((b : ℝ) - 1) : ℝ) : ℂ) * ((-s) * (t : ℂ) ^ (-s - 1)))‖ ≤
        ((b : ℝ) + 1 + ‖s‖) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b *
          (n : ℝ) ^ (-s.re - 1) := by
    intro t ht
    have ht3 : (3 : ℝ) ≤ t := hn1_ge.trans ht.1
    have ht0 : 0 < t := by linarith
    have hlogt1 : (1 : ℝ) ≤ Real.log t := hlogn_ge1.trans (Real.log_le_log hn_pos ht.1)
    have hlogt_le : Real.log t ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_le_log ht0 ht.2
    have hlogn1_ge1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := hlogt1.trans hlogt_le
    have ht_inv_pow : t⁻¹ * t ^ (-s.re) = t ^ (-s.re - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht0]; congr 1; ring
    have ht_pow_le : t ^ (-s.re - 1) ≤ (n : ℝ) ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by linarith)
    have hpow_b2 : (Real.log t) ^ ((b : ℝ) - 2) ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ b := by
      calc (Real.log t) ^ ((b : ℝ) - 2)
        _ ≤ (Real.log t) ^ (b : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogt1 (by linarith)
        _ = (Real.log t) ^ b := Real.rpow_natCast _ _
        _ ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ b := pow_le_pow_left₀ (by linarith) hlogt_le b
    have hpow_b1 : (Real.log t) ^ ((b : ℝ) - 1) ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ b := by
      calc (Real.log t) ^ ((b : ℝ) - 1)
        _ ≤ (Real.log t) ^ (b : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogt1 (by linarith)
        _ = (Real.log t) ^ b := Real.rpow_natCast _ _
        _ ≤ (Real.log ((n + 1 : ℕ) : ℝ)) ^ b := pow_le_pow_left₀ (by linarith) hlogt_le b
    have hnorm1 : ‖(((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ) *
        (t : ℂ) ^ (-s))‖ ≤ ((b : ℝ) + 1) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b *
          (n : ℝ) ^ (-s.re - 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re,
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        abs_of_nonneg (inv_nonneg.mpr ht0.le)]
      have habs : |(b : ℝ) - 1| ≤ (b : ℝ) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(b : ℝ) - 1| * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ * t ^ (-s.re)
        _ = |(b : ℝ) - 1| * (Real.log t) ^ ((b : ℝ) - 2) * t ^ (-s.re - 1) := by
            rw [mul_assoc _ t⁻¹, ht_inv_pow]
        _ ≤ ((b : ℝ) + 1) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) := by
            gcongr
    have hnorm2 : ‖(((Real.log t) ^ ((b : ℝ) - 1) : ℝ) : ℂ) *
        ((-s) * (t : ℂ) ^ (-s - 1))‖ ≤ ‖s‖ * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b *
          (n : ℝ) ^ (-s.re - 1) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.neg_re, Complex.one_re]
      calc (Real.log t) ^ ((b : ℝ) - 1) * (‖s‖ * t ^ (-s.re - 1))
        _ = ‖s‖ * (Real.log t) ^ ((b : ℝ) - 1) * t ^ (-s.re - 1) := by ring
        _ ≤ ‖s‖ * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) := by gcongr
    calc ‖(((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (-s) +
            (((Real.log t) ^ ((b : ℝ) - 1) : ℝ) : ℂ) * ((-s) * (t : ℂ) ^ (-s - 1)))‖
      _ ≤ ‖(((((b : ℝ) - 1) * (Real.log t) ^ ((b : ℝ) - 2) * t⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ (-s))‖ +
          ‖(((Real.log t) ^ ((b : ℝ) - 1) : ℝ) : ℂ) * ((-s) * (t : ℂ) ^ (-s - 1))‖ :=
          norm_add_le _ _
      _ ≤ ((b : ℝ) + 1) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) +
          ‖s‖ * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) :=
          add_le_add hnorm1 hnorm2
      _ = ((b : ℝ) + 1 + ‖s‖) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) := by
          ring
  have hle_ab : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hle_ab) (Set.right_mem_Icc.mpr hle_ab)
  have hdist : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    push_cast; rw [add_sub_cancel_left, norm_one]
  simpa [hdist] using hmvt

/-- Discrete Abel summation bound for prime sums of the Selberg--Delange co-factor:
if $\|\sum_{p \le n} g(p)\log p\| \le B_1 n / (\log n)^{A_0}$ for all $N_1 \le n \le N_2$
($3 \le N_1 \le N_2$), $A_0 \ge b + 2$, and $\mathrm{Re}(s) \ge 1/2$, then
$\|\sum_{N_1 < p \le N_2} g(p)(-\log p)^b p^{-s}\| \le
  B_1 (1 + 2^b + 2^b (b + 1 + \|s\|)) \cdot N_2^{\max(0, 1 - \mathrm{Re}(s))} /
    (\log N_1)^{A_0 - b - 1}$. -/
theorem norm_sum_primes_cofactor_cpow_le {g : ℕ → ℂ} {B₁ A₀ : ℝ}
    (hB₁ : 0 ≤ B₁) {b : ℕ} (hA₀ : (b : ℝ) + 2 ≤ A₀)
    {N₁ N₂ : ℕ} (hN₁ : 3 ≤ N₁) (hN : N₁ ≤ N₂)
    (hE : ∀ n : ℕ, N₁ ≤ n → n ≤ N₂ →
      ‖∑ p ∈ Nat.primesLE n, g p * (Real.log p : ℂ)‖ ≤
        B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀)
    {s : ℂ} (hs_re : (1 / 2 : ℝ) ≤ s.re) :
    ‖∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
        g p * (-(Real.log (p : ℝ) : ℂ)) ^ b * (p : ℂ) ^ (-s)‖ ≤
      B₁ * (1 + 2 ^ b + 2 ^ b * ((b : ℝ) + 1 + ‖s‖)) *
        ((N₂ : ℝ) ^ (max 0 (1 - s.re))) / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hlogN₁_ge1 : (1 : ℝ) ≤ Real.log (N₁ : ℝ) := by
    have h1 : Real.exp 1 ≤ (N₁ : ℝ) := (Real.exp_one_lt_d9.le).trans (by
      have : (3 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
      linarith)
    exact (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h1
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) := lt_of_lt_of_le zero_lt_one hlogN₁_ge1
  rcases eq_or_lt_of_le hN with rfl | hN_lt
  · simp only [Finset.sdiff_self, Finset.sum_empty, norm_zero]
    positivity
  -- Factor out `(-1)^b`
  have hsign : ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
        g p * (-(Real.log (p : ℝ) : ℂ)) ^ b * (p : ℂ) ^ (-s) =
      (-1 : ℂ) ^ b * ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
        g p * (Real.log (p : ℝ) : ℂ) ^ b * (p : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show -(Real.log (p : ℝ) : ℂ) = (-1 : ℂ) * (Real.log (p : ℝ) : ℂ) by ring, mul_pow]
    ring
  rw [hsign, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  let E : ℕ → ℂ := fun n ↦ ∑ p ∈ Nat.primesLE n, g p * (Real.log p : ℂ)
  let φ : ℕ → ℂ := fun n ↦
    (((Real.log (n : ℝ)) ^ b / Real.log (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-s)
  have hdiff_eq : ∀ n ∈ Finset.Ioc N₁ N₂,
      E n - E (n - 1) = if n.Prime then g n * (Real.log n : ℂ) else 0 := by
    intro n hn
    have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hprimes : Nat.primesLE n =
        if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
      split_ifs with hp
      · ext q
        simp only [Nat.mem_primesLE, Finset.mem_insert]
        constructor
        · rintro ⟨hq1, hq2⟩
          rcases eq_or_lt_of_le hq1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, hq2⟩
        · rintro (rfl | ⟨hq1, hq2⟩)
          · exact ⟨le_rfl, hp⟩
          · exact ⟨by omega, hq2⟩
      · ext q; simp only [Nat.mem_primesLE]
        refine ⟨fun ⟨hq1, hq2⟩ ↦ ⟨?_, hq2⟩, fun ⟨hq1, hq2⟩ ↦ ⟨by omega, hq2⟩⟩
        have hne : q ≠ n := fun h ↦ hp (h ▸ hq2)
        omega
    dsimp only [E]
    rw [hprimes]
    split_ifs with hp
    · have hnot : n ∉ Nat.primesLE (n - 1) := by simp [Nat.mem_primesLE]; omega
      rw [Finset.sum_insert hnot, add_sub_cancel_right]
    · rw [sub_self]
  have hsum_eq : ∑ p ∈ Nat.primesLE N₂ \ Nat.primesLE N₁,
        g p * (Real.log (p : ℝ) : ℂ) ^ b * (p : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Ioc N₁ N₂, (E n - E (n - 1)) * φ n := by
    have hset : Nat.primesLE N₂ \ Nat.primesLE N₁ = (Finset.Ioc N₁ N₂).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨?_, h1⟩, h2⟩
        by_contra hc
        exact h3 ⟨by omega, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h2, h3⟩, fun ⟨h4, _⟩ ↦ by omega⟩
    rw [hset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [hdiff_eq n hn]
    split_ifs with hp
    · have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by
        have h2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hp.one_lt
        exact Complex.ofReal_ne_zero.mpr (Real.log_pos h2).ne'
      dsimp only [φ]
      rw [Complex.ofReal_div, Complex.ofReal_pow]
      field_simp [hlog_ne]
    · simp
  rw [hsum_eq, abel_sum_Ioc hN_lt]
  set δ : ℝ := max 0 (1 - s.re)
  have hδ0 : 0 ≤ δ := le_max_left _ _
  have h1s_le : 1 - s.re ≤ δ := le_max_right _ _
  have hlog_succ : ∀ n : ℕ, 3 ≤ n → Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hterm_N2 : ‖E N₂ * φ N₂‖ ≤
      B₁ * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
    have hm_pos : (0 : ℝ) < (N₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogm_ge : Real.log (N₁ : ℝ) ≤ Real.log (N₂ : ℝ) :=
      Real.log_le_log hN₁_pos (by exact_mod_cast hN)
    have hlogm_ge1 : (1 : ℝ) ≤ Real.log (N₂ : ℝ) := hlogN₁_ge1.trans hlogm_ge
    have hlogm_pos : 0 < Real.log (N₂ : ℝ) := lt_of_lt_of_le zero_lt_one hlogm_ge1
    rw [norm_mul]
    have hEm := hE N₂ hN le_rfl
    have hφm : ‖φ N₂‖ = (Real.log (N₂ : ℝ)) ^ b / Real.log (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re) := by
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, Complex.neg_re]
    rw [hφm]
    calc ‖E N₂‖ * ((Real.log (N₂ : ℝ)) ^ b / Real.log (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re))
      _ ≤ (B₁ * (N₂ : ℝ) / (Real.log (N₂ : ℝ)) ^ A₀) *
          ((Real.log (N₂ : ℝ)) ^ b / Real.log (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re)) :=
          mul_le_mul_of_nonneg_right hEm (by positivity)
      _ = B₁ * ((N₂ : ℝ) ^ (1 - s.re)) / (Real.log (N₂ : ℝ)) ^ (A₀ - (b : ℝ) + 1) := by
          have hm1_pow : (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re) = (N₂ : ℝ) ^ (1 - s.re) := by
            rw [show (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re) = (N₂ : ℝ) ^ (1 : ℝ) * (N₂ : ℝ) ^ (-s.re) by
              rw [Real.rpow_one], ← Real.rpow_add hm_pos, sub_eq_add_neg]
          have hlog_pow : (Real.log (N₂ : ℝ)) ^ b / (Real.log (N₂ : ℝ)) ^ A₀ / Real.log (N₂ : ℝ) =
              ((Real.log (N₂ : ℝ)) ^ (A₀ - (b : ℝ) + 1))⁻¹ := by
            rw [← Real.rpow_natCast (Real.log (N₂ : ℝ)) b, ← Real.rpow_sub hlogm_pos,
              div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlogm_pos,
              ← Real.rpow_neg hlogm_pos.le]
            congr 1; ring
          calc (B₁ * (N₂ : ℝ) / (Real.log (N₂ : ℝ)) ^ A₀) *
                ((Real.log (N₂ : ℝ)) ^ b / Real.log (N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re))
            _ = B₁ * ((N₂ : ℝ) * (N₂ : ℝ) ^ (-s.re)) *
                ((Real.log (N₂ : ℝ)) ^ b / (Real.log (N₂ : ℝ)) ^ A₀ / Real.log (N₂ : ℝ)) := by ring
            _ = B₁ * (N₂ : ℝ) ^ (1 - s.re) * ((Real.log (N₂ : ℝ)) ^ (A₀ - (b : ℝ) + 1))⁻¹ := by
                rw [hm1_pow, hlog_pow]
            _ = B₁ * (N₂ : ℝ) ^ (1 - s.re) / (Real.log (N₂ : ℝ)) ^ (A₀ - (b : ℝ) + 1) :=
                (div_eq_mul_inv _ _).symm
      _ ≤ B₁ * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
          have hm_ge1 : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₂)
          have hm_le : (N₂ : ℝ) ^ (1 - s.re) ≤ (N₂ : ℝ) ^ δ :=
            Real.rpow_le_rpow_of_exponent_le hm_ge1 h1s_le
          have hlog_ge : (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) ≤
              (Real.log (N₂ : ℝ)) ^ (A₀ - (b : ℝ) + 1) :=
            (Real.rpow_le_rpow hlogN₁_pos.le hlogm_ge (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_le hlogm_ge1 (by linarith))
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_ge
  have hterm_N1 : ‖E N₁ * φ (N₁ + 1)‖ ≤
      B₁ * 2 ^ b * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
    have hN1_succ_pos : (0 : ℝ) < ((N₁ + 1 : ℕ) : ℝ) := by positivity
    have hlog_ge : Real.log (N₁ : ℝ) ≤ Real.log ((N₁ + 1 : ℕ) : ℝ) :=
      Real.log_le_log hN₁_pos (by exact_mod_cast Nat.le_succ N₁)
    have hlog_le : Real.log ((N₁ + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N₁ : ℝ) := hlog_succ N₁ hN₁
    have hφ1 : ‖φ (N₁ + 1)‖ ≤ 2 ^ b * (Real.log (N₁ : ℝ)) ^ b / Real.log (N₁ : ℝ) *
        (N₁ : ℝ) ^ (-s.re) := by
      dsimp only [φ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hN1_succ_pos, Complex.neg_re]
      have hpow_le : ((N₁ + 1 : ℕ) : ℝ) ^ (-s.re) ≤ (N₁ : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos hN₁_pos (by exact_mod_cast Nat.le_succ N₁) (by linarith)
      have hlogb : (Real.log ((N₁ + 1 : ℕ) : ℝ)) ^ b ≤ 2 ^ b * (Real.log (N₁ : ℝ)) ^ b := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hlog_le b
      have hdiv_le : (Real.log ((N₁ + 1 : ℕ) : ℝ)) ^ b / Real.log ((N₁ + 1 : ℕ) : ℝ) ≤
          2 ^ b * (Real.log (N₁ : ℝ)) ^ b / Real.log (N₁ : ℝ) :=
        div_le_div₀ (by positivity) hlogb hlogN₁_pos hlog_ge
      exact mul_le_mul hdiv_le hpow_le (by positivity) (by positivity)
    rw [norm_mul]
    have hE1 := hE N₁ le_rfl hN
    calc ‖E N₁‖ * ‖φ (N₁ + 1)‖
      _ ≤ (B₁ * (N₁ : ℝ) / (Real.log (N₁ : ℝ)) ^ A₀) *
          (2 ^ b * (Real.log (N₁ : ℝ)) ^ b / Real.log (N₁ : ℝ) * (N₁ : ℝ) ^ (-s.re)) :=
          mul_le_mul hE1 hφ1 (norm_nonneg _) (by positivity)
      _ = B₁ * 2 ^ b * ((N₁ : ℝ) ^ (1 - s.re)) / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) + 1) := by
          have hm1_pow : (N₁ : ℝ) * (N₁ : ℝ) ^ (-s.re) = (N₁ : ℝ) ^ (1 - s.re) := by
            rw [show (N₁ : ℝ) * (N₁ : ℝ) ^ (-s.re) = (N₁ : ℝ) ^ (1 : ℝ) * (N₁ : ℝ) ^ (-s.re) by
              rw [Real.rpow_one], ← Real.rpow_add hN₁_pos, sub_eq_add_neg]
          have hlog_pow : (Real.log (N₁ : ℝ)) ^ b / (Real.log (N₁ : ℝ)) ^ A₀ / Real.log (N₁ : ℝ) =
              ((Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) + 1))⁻¹ := by
            rw [← Real.rpow_natCast (Real.log (N₁ : ℝ)) b, ← Real.rpow_sub hlogN₁_pos,
              div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hlogN₁_pos,
              ← Real.rpow_neg hlogN₁_pos.le]
            congr 1; ring
          calc (B₁ * (N₁ : ℝ) / (Real.log (N₁ : ℝ)) ^ A₀) *
                (2 ^ b * (Real.log (N₁ : ℝ)) ^ b / Real.log (N₁ : ℝ) * (N₁ : ℝ) ^ (-s.re))
            _ = B₁ * 2 ^ b * ((N₁ : ℝ) * (N₁ : ℝ) ^ (-s.re)) *
                ((Real.log (N₁ : ℝ)) ^ b / (Real.log (N₁ : ℝ)) ^ A₀ / Real.log (N₁ : ℝ)) := by ring
            _ = B₁ * 2 ^ b * (N₁ : ℝ) ^ (1 - s.re) *
                ((Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) + 1))⁻¹ := by rw [hm1_pow, hlog_pow]
            _ = B₁ * 2 ^ b * (N₁ : ℝ) ^ (1 - s.re) /
                (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) + 1) := (div_eq_mul_inv _ _).symm
      _ ≤ B₁ * 2 ^ b * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
          have h1_ge1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₁)
          have hm_le : (N₁ : ℝ) ^ (1 - s.re) ≤ (N₂ : ℝ) ^ δ :=
            (Real.rpow_le_rpow_of_exponent_le h1_ge1 h1s_le).trans
              (Real.rpow_le_rpow hN₁_pos.le (by exact_mod_cast hN) hδ0)
          have hlog_ge' : (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) ≤
              (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le hlogN₁_ge1 (by linarith)
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_ge'
  -- Interior sum via telescoping integral comparison
  set p : ℝ := A₀ - (b : ℝ)
  have hp2 : 2 ≤ p := by dsimp only [p]; linarith
  have hsum_int : ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
      ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ ≤
      ((Real.log (N₁ : ℝ)) ^ (p - 1))⁻¹ := by
    let F : ℝ → ℝ := fun t ↦ -((p - 1)⁻¹ * (Real.log t) ^ (1 - p))
    have hF_deriv : ∀ n ∈ Finset.Ico (N₁ + 1) N₂,
        ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ ≤ F (n : ℝ) - F ((n - 1 : ℕ) : ℝ) := by
      intro n hn
      have hn_gt : N₁ + 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn1_ge : N₁ ≤ n - 1 := by omega
      have ha_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hab : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      have hd : ∀ t ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
          HasDerivAt F ((t * (Real.log t) ^ p)⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have ht_ge : (N₁ : ℝ) ≤ t := le_trans (by exact_mod_cast hn1_ge) ht.1
        have ht_pos : 0 < t := lt_of_lt_of_le hN₁_pos ht_ge
        have hlogt_ge1 : 1 ≤ Real.log t := hlogN₁_ge1.trans (Real.log_le_log hN₁_pos ht_ge)
        have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le zero_lt_one hlogt_ge1
        have hd1 : HasDerivAt (fun u ↦ (Real.log u) ^ (1 - p))
            ((1 - p) * (Real.log t) ^ (1 - p - 1) * t⁻¹) t :=
          ((Real.hasDerivAt_log ht_pos.ne').rpow_const (Or.inl hlogt_pos.ne')).congr_deriv (by ring)
        have hd2 := (hd1.const_mul (p - 1)⁻¹).neg
        refine hd2.congr_deriv ?_
        have hp1_ne : p - 1 ≠ 0 := by linarith
        rw [show 1 - p - 1 = -p by ring, Real.rpow_neg hlogt_pos.le, mul_inv]
        field_simp [hp1_ne, ht_pos.ne']
        ring
      have hcont : ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ p)⁻¹)
          (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
        rw [Set.uIcc_of_le hab]
        intro t ht
        have ht_ge : (N₁ : ℝ) ≤ t := le_trans (by exact_mod_cast hn1_ge) ht.1
        have ht_pos : 0 < t := lt_of_lt_of_le hN₁_pos ht_ge
        have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN₁_pos (Real.log_le_log hN₁_pos ht_ge)
        have hne : t * (Real.log t) ^ p ≠ 0 :=
          mul_ne_zero ht_pos.ne' (Real.rpow_pos_of_pos hlogt_pos p).ne'
        refine ContinuousAt.continuousWithinAt ?_
        have h1 : ContinuousAt (fun u ↦ u * (Real.log u) ^ p) t :=
          continuousAt_id.mul ((Real.continuousAt_log ht_pos.ne').rpow_const (Or.inl hlogt_pos.ne'))
        exact h1.inv₀ hne
      have hint : IntervalIntegrable (fun t : ℝ ↦ (t * (Real.log t) ^ p)⁻¹)
          volume ((n - 1 : ℕ) : ℝ) (n : ℝ) := hcont.intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
      rw [← hftc]
      have hconst : ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ =
          ∫ _ in ((n - 1 : ℕ) : ℝ)..(n : ℝ), ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint fun t ht ↦ ?_
      have ht_ge : (N₁ : ℝ) ≤ t := le_trans (by exact_mod_cast hn1_ge) ht.1
      have ht_pos : 0 < t := lt_of_lt_of_le hN₁_pos ht_ge
      have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogN₁_pos (Real.log_le_log hN₁_pos ht_ge)
      have hle_mul : t * (Real.log t) ^ p ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ p :=
        mul_le_mul ht.2 (Real.rpow_le_rpow hlogt_pos.le (Real.log_le_log ht_pos ht.2) (by linarith))
          (by positivity) (by positivity)
      exact inv_anti₀ (mul_pos ht_pos (Real.rpow_pos_of_pos hlogt_pos p)) hle_mul
    have htele : ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (F (n : ℝ) - F ((n - 1 : ℕ) : ℝ)) =
        F ((N₂ - 1 : ℕ) : ℝ) - F (N₁ : ℝ) := by
      have hshift : ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (F (n : ℝ) - F ((n - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico N₁ (N₂ - 1), (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) := by
        refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro k _; omega
        · intro n hn
          simp only [Finset.mem_Ico] at hn
          have h1 : n - 1 + 1 = n := by omega
          rw [h1]
      rw [hshift, Finset.sum_Ico_sub (fun k ↦ F (k : ℝ)) (by omega : N₁ ≤ N₂ - 1)]
    have hF_nonpos : F ((N₂ - 1 : ℕ) : ℝ) ≤ 0 := by
      dsimp only [F]
      have hlog_nn : 0 ≤ Real.log ((N₂ - 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₂ - 1))
      have : 0 ≤ (p - 1)⁻¹ * (Real.log ((N₂ - 1 : ℕ) : ℝ)) ^ (1 - p) := by
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg hlog_nn _)
      linarith
    have hneg_FN1 : -F (N₁ : ℝ) ≤ ((Real.log (N₁ : ℝ)) ^ (p - 1))⁻¹ := by
      dsimp only [F]
      rw [neg_neg, show 1 - p = -(p - 1) by ring, Real.rpow_neg hlogN₁_pos.le]
      have hp1_le : (p - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith [inv_nonneg.mpr (Real.rpow_nonneg hlogN₁_pos.le (p - 1))]
    calc ∑ n ∈ Finset.Ico (N₁ + 1) N₂, ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹
      _ ≤ ∑ n ∈ Finset.Ico (N₁ + 1) N₂, (F (n : ℝ) - F ((n - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hF_deriv
      _ = F ((N₂ - 1 : ℕ) : ℝ) - F (N₁ : ℝ) := htele
      _ ≤ -F (N₁ : ℝ) := by linarith
      _ ≤ ((Real.log (N₁ : ℝ)) ^ (p - 1))⁻¹ := hneg_FN1
  have hinterior : ‖∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n)‖ ≤
      B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ /
        (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
    calc ‖∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n)‖
      _ ≤ ∑ n ∈ Finset.Ico (N₁ + 1) N₂, ‖E n * (φ (n + 1) - φ n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (N₁ + 1) N₂,
          (B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ) *
            ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : N₁ ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
          have hn2 : n ≤ N₂ := (Finset.mem_Ico.mp hn).2.le
          have hn3 : 3 ≤ n := hN₁.trans hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) :=
            hlogN₁_ge1.trans (Real.log_le_log hN₁_pos (by exact_mod_cast hn1))
          have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
          rw [norm_mul]
          have hEn := hE n hn1 hn2
          have hdiff := norm_sub_cpow_log_le hs_re hn3 (b := b)
          have hlog_n1_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
          have hlog_b : (Real.log ((n + 1 : ℕ) : ℝ)) ^ b ≤ 2 ^ b * (Real.log (n : ℝ)) ^ b := by
            rw [← mul_pow]; exact pow_le_pow_left₀ hlog_n1_nn (hlog_succ n hn3) b
          have hdiff' : ‖φ (n + 1) - φ n‖ ≤
              ((b : ℝ) + 1 + ‖s‖) * 2 ^ b * (Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) := by
            have h1 : ‖φ (n + 1) - φ n‖ ≤
                ((b : ℝ) + 1 + ‖s‖) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1) :=
              hdiff
            refine h1.trans ?_
            have h2 : ((b : ℝ) + 1 + ‖s‖) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ b *
                  (n : ℝ) ^ (-s.re - 1) ≤
                ((b : ℝ) + 1 + ‖s‖) * (2 ^ b * (Real.log (n : ℝ)) ^ b) *
                  (n : ℝ) ^ (-s.re - 1) := by gcongr
            linarith only [h2]
          have hpow_n : (n : ℝ) * (n : ℝ) ^ (-s.re - 1) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
            rw [show (n : ℝ) * (n : ℝ) ^ (-s.re - 1) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-s.re - 1) by
              rw [Real.rpow_one], ← Real.rpow_add hn_pos, ← Real.rpow_neg_one (n : ℝ),
              ← Real.rpow_add hn_pos]
            congr 1; ring
          have hlog_p : (Real.log (n : ℝ)) ^ b / (Real.log (n : ℝ)) ^ A₀ =
              ((Real.log (n : ℝ)) ^ p)⁻¹ := by
            rw [← Real.rpow_natCast (Real.log (n : ℝ)) b, ← Real.rpow_sub hlogn_pos,
              ← Real.rpow_neg hlogn_pos.le]
            congr 1; dsimp only [p]; ring
          have hn_le_N2 : (n : ℝ) ^ (1 - s.re) ≤ (N₂ : ℝ) ^ δ := by
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            exact (Real.rpow_le_rpow_of_exponent_le hn_ge1 h1s_le).trans
              (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn2) hδ0)
          calc ‖E n‖ * ‖φ (n + 1) - φ n‖
            _ ≤ (B₁ * (n : ℝ) / (Real.log (n : ℝ)) ^ A₀) *
                (((b : ℝ) + 1 + ‖s‖) * 2 ^ b * (Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-s.re - 1)) :=
                mul_le_mul hEn hdiff' (norm_nonneg _) (by positivity)
            _ = B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * ((n : ℝ) * (n : ℝ) ^ (-s.re - 1)) *
                ((Real.log (n : ℝ)) ^ b / (Real.log (n : ℝ)) ^ A₀) := by ring
            _ = B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (n : ℝ) ^ (1 - s.re) *
                ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ := by
                rw [hpow_n, hlog_p, mul_inv]; ring
            _ ≤ B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ *
                ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ := by gcongr
      _ = B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ *
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂, ((n : ℝ) * (Real.log (n : ℝ)) ^ p)⁻¹ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ *
          ((Real.log (N₁ : ℝ)) ^ (p - 1))⁻¹ := by gcongr
      _ = B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ /
          (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
          rw [div_eq_mul_inv]
  have htri1 := norm_sub_le (E N₂ * φ N₂ - E N₁ * φ (N₁ + 1))
    (∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n))
  have htri2 := norm_sub_le (E N₂ * φ N₂) (E N₁ * φ (N₁ + 1))
  calc ‖E N₂ * φ N₂ - E N₁ * φ (N₁ + 1) -
          ∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n)‖
    _ ≤ ‖E N₂ * φ N₂‖ + ‖E N₁ * φ (N₁ + 1)‖ +
        ‖∑ n ∈ Finset.Ico (N₁ + 1) N₂, E n * (φ (n + 1) - φ n)‖ := by linarith only [htri1, htri2]
    _ ≤ B₁ * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
        B₁ * 2 ^ b * (N₂ : ℝ) ^ δ / (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) +
        B₁ * (2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ /
          (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by
        linarith only [hterm_N2, hterm_N1, hinterior]
    _ = B₁ * (1 + 2 ^ b + 2 ^ b * ((b : ℝ) + 1 + ‖s‖)) * (N₂ : ℝ) ^ δ /
          (Real.log (N₁ : ℝ)) ^ (A₀ - (b : ℝ) - 1) := by ring

end PaperLib
