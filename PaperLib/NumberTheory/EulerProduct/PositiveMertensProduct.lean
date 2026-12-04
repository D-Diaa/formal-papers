module

public import PaperLib.NumberTheory.EulerProduct.MertensProduct

import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Quadratic Prime Euler Products and Positive-Sign Mertens Products

This module develops the quadratic prime Euler product for $1 / \zeta(2) = 6 / \pi^2$ and the
positive-sign Mertens product asymptotics:
* the algebraic factorization
  $1 + 1 / p = (1 - 1 / p^2) \cdot p / (p - 1)$ across arbitrary finite sets of primes;
* the quadratic prime Euler product limit
  $\prod_{1 \le p \le \lfloor x \rfloor} (1 - 1 / p^2) \to 6 / \pi^2$ together with the monotone
  positivity bound and explicit $O(1 / N)$ / $O(1 / x)$ tail bounds;
* the positive-sign Mertens product asymptotics
  $\frac{1}{\log x} \prod_{1 \le p \le \lfloor x \rfloor} (1 + 1 / p) =
  \frac{6 e^\gamma}{\pi^2} + O(1 / \log x)$ for real cutoffs $x \ge 2$ and its strict discrete
  counterpart $\frac{1}{\log n} \prod_{p < n} (1 + 1 / p) =
  \frac{6 e^\gamma}{\pi^2} + O(1 / \log n)$ for $n \ge 2$;
* logarithmic inversion to the Euler--Mascheroni constant
  $\log\!\left(\frac{\pi^2}{6 \log n} \prod_{p < n} (1 + 1 / p)\right) = \gamma + O(1 / \log n)$,
  accompanied by strict positivity of the logarithm argument for $n \ge 2$ and concrete evaluation
  witnesses at $n = 6$ ($x = 5$).

## Main declarations

- `EulerProduct.prod_prime_one_add_inv_eq_mul`
- `EulerProduct.tendsto_prod_prime_one_sub_inv_sq_nat`,
  `EulerProduct.tendsto_prod_prime_one_sub_inv_sq`,
  `EulerProduct.prod_prime_one_sub_inv_sq_sub_nonneg`,
  `EulerProduct.abs_prod_prime_one_sub_inv_sq_sub_le_inv`,
  `EulerProduct.abs_prod_prime_one_sub_inv_sq_sub_le`,
  `EulerProduct.exists_abs_prod_prime_one_sub_inv_sq_sub_le`,
  `EulerProduct.prod_prime_five_one_sub_inv_sq`
- `EulerProduct.tendsto_prod_prime_one_add_inv_div_log`,
  `EulerProduct.exists_abs_prod_prime_one_add_inv_div_log_sub_le`,
  `EulerProduct.exists_abs_prod_prime_lt_one_add_inv_div_log_sub_le`,
  `EulerProduct.tendsto_prod_prime_lt_one_add_inv_div_log`,
  `EulerProduct.prod_prime_lt_six_one_add_inv`
- `EulerProduct.pi_sq_div_six_mul_prod_prime_lt_one_add_inv_pos`,
  `EulerProduct.tendsto_log_pi_sq_div_six_mul_prod_prime_lt_one_add_inv_div_log`,
  `EulerProduct.exists_abs_log_pi_sq_div_six_mul_prod_prime_lt_sub_le`,
  `EulerProduct.isBigO_log_pi_sq_div_six_mul_prod_prime_lt_sub_eulerMascheroniConstant`
-/

@[expose] public section

open Asymptotics Filter Finset
open scoped Topology

namespace EulerProduct

/-! ### Quadratic Prime Euler Product for `1 / ζ(2) = 6 / π^2` -/

section QuadraticEulerProduct

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (s : Finset α)
    {a : α → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, sub_zero, prod_empty, le_refl]
  | insert x s hxs ih =>
    have hx := ha x (mem_insert_self x s)
    have hs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi ↦ (hs i hi).1
    have hih := ih hs
    rw [sum_insert hxs, prod_insert hxs]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith [hx.2])
    have hprod_nn : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx.1 hsum_nn
    linarith

private lemma sum_Icc_inv_sq_le_inv_sub_inv {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ k ∈ Icc (N + 1) M, (1 / (k : ℝ) ^ 2) ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    have hempty : Icc (N + 1) N = ∅ := Icc_eq_empty (by omega)
    rw [hempty, sum_empty, sub_self]
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : N + 1 ≤ m + 1)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hm1' : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hsub : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp
        ring
      rw [hsub]
      exact one_div_le_one_div_of_le (mul_pos hm_pos hm1') (by nlinarith)
    linarith

private lemma filter_Icc_one_prime_eq_primesBelow_succ (N : ℕ) :
    (Icc 1 N).filter Nat.Prime = (N + 1).primesBelow := by
  ext p
  simp only [mem_filter, mem_Icc, Nat.mem_primesBelow]
  exact ⟨fun ⟨⟨_, hpN⟩, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨hpN, hp⟩ ↦ ⟨⟨hp.one_le, by omega⟩, hp⟩⟩

/-- **Quadratic prime Euler product limit (natural cutoff)**:
$\prod_{1 \le p \le N,\, p\text{ prime}} (1 - 1 / p^2) \to 6 / \pi^2$ as $N \to \infty$. -/
theorem tendsto_prod_prime_one_sub_inv_sq_nat :
    Tendsto (fun N : ℕ ↦ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ 1 / (n : ℝ) ^ 2
      map_zero' := by simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, div_zero]
      map_one' := by simp only [Nat.cast_one, one_pow, div_one]
      map_mul' := fun m n ↦ by push_cast; ring }
  have hsum : Summable (fun n : ℕ ↦ ‖f n‖) := by
    refine hasSum_zeta_two.summable.congr fun n ↦ ?_
    change (1 : ℝ) / (n : ℝ) ^ 2 = ‖(1 : ℝ) / (n : ℝ) ^ 2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have heuler := eulerProduct_completely_multiplicative hsum
  have htsum : (∑' n : ℕ, f n) = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [htsum] at heuler
  have hpi_ne : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hinv := heuler.inv₀ hpi_ne
  have hlim : (Real.pi ^ 2 / 6)⁻¹ = 6 / Real.pi ^ 2 := by field_simp
  rw [hlim] at hinv
  have hcomp := hinv.comp (tendsto_add_atTop_nat 1)
  refine hcomp.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [filter_Icc_one_prime_eq_primesBelow_succ, ← prod_inv_distrib]
  refine prod_congr rfl fun p _ ↦ ?_
  simp only [inv_inv, f, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk]

/-- **Quadratic prime Euler product limit (real cutoff)**:
$\prod_{1 \le p \le \lfloor x \rfloor,\, p\text{ prime}} (1 - 1 / p^2) \to 6 / \pi^2$
as $x \to \infty$. -/
theorem tendsto_prod_prime_one_sub_inv_sq :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2))
      atTop (𝓝 (6 / Real.pi ^ 2)) :=
  tendsto_prod_prime_one_sub_inv_sq_nat.comp tendsto_nat_floor_atTop

private lemma prod_prime_one_sub_inv_sq_pos (N : ℕ) :
    0 < ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) := by
  refine prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

private lemma prod_prime_one_sub_inv_sq_le_one (N : ℕ) :
    ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) ≤ 1 := by
  refine prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  · have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    linarith

private lemma prod_prime_one_sub_inv_sq_antitone :
    Antitone (fun N : ℕ ↦ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) := by
  intro N M hNM
  dsimp only
  have hsub : (Icc 1 N).filter Nat.Prime ⊆ (Icc 1 M).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hNM⟩, hp.2⟩
  rw [← prod_sdiff hsub]
  have htail : ∏ p ∈ (Icc 1 M).filter Nat.Prime \ (Icc 1 N).filter Nat.Prime,
      (1 - 1 / (p : ℝ) ^ 2) ≤ 1 := by
    refine prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
        by exact_mod_cast (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    · have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
  calc (∏ p ∈ (Icc 1 M).filter Nat.Prime \ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) *
        ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)
      ≤ 1 * ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right htail (prod_prime_one_sub_inv_sq_pos N).le
    _ = ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) := one_mul _

/-- Every partial quadratic prime Euler product exceeds its limit $6 / \pi^2$:
$0 \le \prod_{1 \le p \le N} (1 - 1 / p^2) - 6 / \pi^2$ for all $N \in \mathbb{N}$. -/
theorem prod_prime_one_sub_inv_sq_sub_nonneg (N : ℕ) :
    0 ≤ (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2 := by
  have hle : 6 / Real.pi ^ 2 ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) :=
    le_of_tendsto tendsto_prod_prime_one_sub_inv_sq_nat
      (eventually_ge_atTop N |>.mono fun M hNM ↦ prod_prime_one_sub_inv_sq_antitone hNM)
  linarith

/-- Explicit $1 / N$ tail bound for the quadratic prime Euler product: for every natural number
$N \ge 1$, $\left|\prod_{1 \le p \le N} (1 - 1 / p^2) - 6 / \pi^2\right| \le 1 / N$. -/
theorem abs_prod_prime_one_sub_inv_sq_sub_le_inv {N : ℕ} (hN : 1 ≤ N) :
    |(∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2| ≤
      1 / (N : ℝ) := by
  rw [abs_of_nonneg (prod_prime_one_sub_inv_sq_sub_nonneg N)]
  have htend :
      Tendsto (fun M : ℕ ↦
          (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) -
            ∏ p ∈ (Icc 1 M).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2))
        atTop (𝓝 ((∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2)) :=
    tendsto_const_nhds.sub tendsto_prod_prime_one_sub_inv_sq_nat
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  have hsub : (Icc 1 N).filter Nat.Prime ⊆ (Icc 1 M).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hNM⟩, hp.2⟩
  set S := (Icc 1 M).filter Nat.Prime \ (Icc 1 N).filter Nat.Prime
  set QN := ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)
  have hQM : ∏ p ∈ (Icc 1 M).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) =
      (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) * QN := by
    rw [← prod_sdiff hsub]
  rw [hQM]
  have hweier : 1 - ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) := by
    refine one_sub_sum_le_prod_one_sub S fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) :=
      by exact_mod_cast (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
    exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num) (by nlinarith)).trans
      (by norm_num : (1 : ℝ) / 4 ≤ 1)⟩
  have hS_sub : S ⊆ Icc (N + 1) M := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpM, hpN⟩
    rcases mem_filter.mp hpM with ⟨hpIcc, hp_prime⟩
    rcases mem_Icc.mp hpIcc with ⟨hp1, hp_leM⟩
    refine mem_Icc.mpr ⟨?_, hp_leM⟩
    by_contra! hlt
    exact hpN (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, by omega⟩, hp_prime⟩)
  have hsum_le : ∑ p ∈ S, (1 / (p : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
    calc ∑ p ∈ S, (1 / (p : ℝ) ^ 2)
        ≤ ∑ k ∈ Icc (N + 1) M, (1 / (k : ℝ) ^ 2) :=
          sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity
      _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := sum_Icc_inv_sq_le_inv_sub_inv hN hNM
      _ ≤ 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have hQN_pos : 0 < QN := prod_prime_one_sub_inv_sq_pos N
  have hQN_le : QN ≤ 1 := prod_prime_one_sub_inv_sq_le_one N
  have h1_sub : 1 - ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by linarith
  calc QN - (∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) * QN
      = (1 - ∏ p ∈ S, (1 - 1 / (p : ℝ) ^ 2)) * QN := by ring
    _ ≤ (1 / (N : ℝ)) * 1 := mul_le_mul h1_sub hQN_le hQN_pos.le (by positivity)
    _ = 1 / (N : ℝ) := mul_one _

/-- Explicit $2 / x$ tail bound for the real-cutoff quadratic prime Euler product: for every
real number $x \ge 2$,
$\left|\prod_{1 \le p \le \lfloor x \rfloor} (1 - 1 / p^2) - 6 / \pi^2\right| \le 2 / x$. -/
theorem abs_prod_prime_one_sub_inv_sq_sub_le {x : ℝ} (hx : 2 ≤ x) :
    |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2| ≤
      2 / x := by
  have hfl_ge : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_cast)
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfl_ge_one : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊)
  have hx_le : x ≤ 2 * (⌊x⌋₊ : ℝ) := by linarith
  calc |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2|
      ≤ 1 / (⌊x⌋₊ : ℝ) := abs_prod_prime_one_sub_inv_sq_sub_le_inv (by omega)
    _ = 2 / (2 * (⌊x⌋₊ : ℝ)) := by field_simp
    _ ≤ 2 / x := div_le_div_of_nonneg_left zero_le_two (by linarith) hx_le

/-- Quantitative $O(1 / x)$ tail bound for the quadratic prime Euler product: there exists $C > 0$
such that for all $x \ge 2$,
$\left|\prod_{1 \le p \le \lfloor x \rfloor} (1 - 1 / p^2) - 6 / \pi^2\right| \le C / x$. -/
theorem exists_abs_prod_prime_one_sub_inv_sq_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)) - 6 / Real.pi ^ 2| ≤
        C / x :=
  ⟨2, two_pos, fun _ hx ↦ abs_prod_prime_one_sub_inv_sq_sub_le hx⟩

/-- Concrete non-vacuity evaluation of the quadratic prime Euler product at $x = 5$:
$\prod_{p \le 5} (1 - 1 / p^2) = (1 - 1/4)(1 - 1/9)(1 - 1/25) = 16 / 25$. -/
theorem prod_prime_five_one_sub_inv_sq :
    ∏ p ∈ (Icc 1 ⌊(5 : ℝ)⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) = 16 / 25 := by
  have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
  have hset : (Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide
  rw [hfl, hset]
  norm_num

end QuadraticEulerProduct

/-! ### Positive-Sign Mertens Product (Real and Strict Discrete Cutoffs) -/

section PositiveMertensProduct

/-- Algebraic factorization of the positive-sign prime Euler product across any finite set of
primes: $\prod_{p \in s} (1 + 1 / p) = \bigl(\prod_{p \in s} (1 - 1 / p^2)\bigr)
\bigl(\prod_{p \in s} p / (p - 1)\bigr)$. -/
theorem prod_prime_one_add_inv_eq_mul {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, (1 + 1 / (p : ℝ))) =
      (∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2)) * ∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Positive-sign Mertens product limit (real cutoff)**:
$\frac{1}{\log x} \prod_{1 \le p \le \lfloor x \rfloor,\, p\text{ prime}} (1 + 1 / p) \to
\frac{6 e^\gamma}{\pi^2}$ as $x \to \infty$. -/
theorem tendsto_prod_prime_one_add_inv_div_log :
    Tendsto (fun x : ℝ ↦
        (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 + 1 / (p : ℝ))) / Real.log x)
      atTop (𝓝 (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2)) := by
  have hmul := tendsto_prod_prime_one_sub_inv_sq.mul tendsto_prod_prime_div_sub_one_div_log
  have hlim : (6 / Real.pi ^ 2) * Real.exp Real.eulerMascheroniConstant =
      6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 := by ring
  rw [hlim] at hmul
  refine hmul.congr fun x ↦ ?_
  rw [← mul_div_assoc, ← prod_prime_one_add_inv_eq_mul fun _ hp ↦ (mem_filter.mp hp).2]

/-- **Quantitative positive-sign Mertens product (real cutoff)**: there exists $C > 0$ such that
for all $x \ge 2$,
$\left|\frac{1}{\log x} \prod_{1 \le p \le \lfloor x \rfloor} (1 + 1 / p) -
\frac{6 e^\gamma}{\pi^2}\right| \le \frac{C}{\log x}$. -/
theorem exists_abs_prod_prime_one_add_inv_div_log_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 + 1 / (p : ℝ))) / Real.log x -
          6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2| ≤ C / Real.log x := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_abs_prod_prime_div_sub_one_div_log_sub_le
  refine ⟨C₂ + 2 * Real.exp Real.eulerMascheroniConstant, by positivity, fun x hx ↦ ?_⟩
  set Q := ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2)
  set R := (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log x
  set L₁ := 6 / Real.pi ^ 2
  set L₂ := Real.exp Real.eulerMascheroniConstant
  have hprod : (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 + 1 / (p : ℝ))) / Real.log x = Q * R := by
    rw [prod_prime_one_add_inv_eq_mul fun _ hp ↦ (mem_filter.mp hp).2, mul_div_assoc]
  have hlim : 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 = L₁ * L₂ := by
    dsimp only [L₁, L₂]; ring
  rw [hprod, hlim]
  have hsplit : Q * R - L₁ * L₂ = Q * (R - L₂) + (Q - L₁) * L₂ := by ring
  rw [hsplit]
  have hQ_pos : 0 < Q := prod_prime_one_sub_inv_sq_pos ⌊x⌋₊
  have hQ_le : Q ≤ 1 := prod_prime_one_sub_inv_sq_le_one ⌊x⌋₊
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hQ_err : |Q - L₁| ≤ 2 / Real.log x :=
    (abs_prod_prime_one_sub_inv_sq_sub_le hx).trans
      (div_le_div_of_nonneg_left zero_le_two hlog_pos hlog_le)
  have hR_err : |R - L₂| ≤ C₂ / Real.log x := hC₂ x hx
  calc |Q * (R - L₂) + (Q - L₁) * L₂|
      ≤ |Q * (R - L₂)| + |(Q - L₁) * L₂| := abs_add_le _ _
    _ = Q * |R - L₂| + |Q - L₁| * L₂ := by
        rw [abs_mul, abs_mul, abs_of_pos hQ_pos, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * (C₂ / Real.log x) + (2 / Real.log x) * L₂ :=
        add_le_add (mul_le_mul hQ_le hR_err (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right hQ_err (Real.exp_pos _).le)
    _ = (C₂ + 2 * Real.exp Real.eulerMascheroniConstant) / Real.log x := by ring

/-- **Quantitative positive-sign Mertens product (strict `< n` cutoff)**: there exists $C > 0$
such that for all natural numbers $n \ge 2$,
$\left|\frac{1}{\log n} \prod_{p < n} (1 + 1 / p) - \frac{6 e^\gamma}{\pi^2}\right| \le
\frac{C}{\log n}$. -/
theorem exists_abs_prod_prime_lt_one_add_inv_div_log_sub_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |(1 / Real.log (n : ℝ)) * (∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))) -
          6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2| ≤ C / Real.log (n : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_prod_prime_one_add_inv_div_log_sub_le
  set L : ℝ := 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2
  have hL_pos : 0 < L := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set M : ℝ := L + C / Real.log 2
  have hM_pos : 0 < M := by positivity
  refine ⟨C + M, by positivity, fun n hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hC_n := hC (n : ℝ) hn_real
  rw [hfl] at hC_n
  set Ple : ℝ := ∏ p ∈ (Icc 1 n).filter Nat.Prime, (1 + 1 / (p : ℝ))
  set Plt : ℝ := ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))
  have hPle_nn : 0 ≤ Ple := prod_nonneg fun p _ ↦ by positivity
  have hPle_div_le : Ple / Real.log (n : ℝ) ≤ M := by
    have h1 : Ple / Real.log (n : ℝ) - L ≤ C / Real.log (n : ℝ) := (le_abs_self _).trans hC_n
    have h2 : C / Real.log (n : ℝ) ≤ C / Real.log 2 :=
      div_le_div_of_nonneg_left hC_pos.le hlog2_pos (Real.log_le_log zero_lt_two hn_real)
    linarith
  have hdiff : |(1 / Real.log (n : ℝ)) * Plt - Ple / Real.log (n : ℝ)| ≤ M / Real.log (n : ℝ) := by
    by_cases hnp : n.Prime
    · have hsets : (Icc 1 n).filter Nat.Prime = insert n ((range n).filter Nat.Prime) := by
        ext p
        simp only [mem_filter, mem_Icc, mem_insert, mem_range]
        constructor
        · rintro ⟨⟨_, hp_le⟩, hp⟩
          rcases eq_or_lt_of_le hp_le with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hp⟩
        · rintro (rfl | ⟨hlt, hp⟩)
          · exact ⟨⟨hnp.one_le, le_rfl⟩, hnp⟩
          · exact ⟨⟨hp.one_le, hlt.le⟩, hp⟩
      have hn_not_mem : n ∉ (range n).filter Nat.Prime := by
        simp only [mem_filter, mem_range, lt_self_iff_false, false_and, not_false_eq_true]
      have hPle_eq : Ple = (1 + 1 / (n : ℝ)) * Plt := by
        dsimp only [Ple, Plt]
        rw [hsets, prod_insert hn_not_mem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hPlt_sub : Plt - Ple = -(1 / ((n : ℝ) + 1)) * Ple := by
        have hPlt_eq : Plt = ((n : ℝ) / ((n : ℝ) + 1)) * Ple := by
          rw [hPle_eq]
          field_simp
        rw [hPlt_eq]
        field_simp
        ring
      have hrewrite :
          (1 / Real.log (n : ℝ)) * Plt - Ple / Real.log (n : ℝ) =
            -(1 / ((n : ℝ) + 1)) * (Ple / Real.log (n : ℝ)) := by
        calc (1 / Real.log (n : ℝ)) * Plt - Ple / Real.log (n : ℝ)
            = (Plt - Ple) / Real.log (n : ℝ) := by ring
          _ = (-(1 / ((n : ℝ) + 1)) * Ple) / Real.log (n : ℝ) := by rw [hPlt_sub]
          _ = -(1 / ((n : ℝ) + 1)) * (Ple / Real.log (n : ℝ)) := by ring
      rw [hrewrite, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hn1_pos),
        abs_of_nonneg (div_nonneg hPle_nn hlogn_pos.le)]
      have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have hinv_le : 1 / ((n : ℝ) + 1) ≤ 1 / Real.log (n : ℝ) :=
        one_div_le_one_div_of_le hlogn_pos hlog_le
      calc 1 / ((n : ℝ) + 1) * (Ple / Real.log (n : ℝ))
          ≤ (1 / Real.log (n : ℝ)) * M :=
            mul_le_mul hinv_le hPle_div_le (div_nonneg hPle_nn hlogn_pos.le)
              (one_div_nonneg.mpr hlogn_pos.le)
        _ = M / Real.log (n : ℝ) := by ring
    · have hsets : (Icc 1 n).filter Nat.Prime = (range n).filter Nat.Prime := by
        ext p
        simp only [mem_filter, mem_Icc, mem_range]
        constructor
        · rintro ⟨⟨_, hp_le⟩, hp⟩
          refine ⟨lt_of_le_of_ne hp_le ?_, hp⟩
          rintro rfl
          exact hnp hp
        · rintro ⟨hlt, hp⟩
          exact ⟨⟨hp.one_le, hlt.le⟩, hp⟩
      have hPle_eq : Ple = Plt := by dsimp only [Ple, Plt]; rw [hsets]
      rw [hPle_eq]
      have hzero : (1 / Real.log (n : ℝ)) * Plt - Plt / Real.log (n : ℝ) = 0 := by ring
      rw [hzero, abs_zero]
      positivity
  calc |(1 / Real.log (n : ℝ)) * Plt - L|
      = |((1 / Real.log (n : ℝ)) * Plt - Ple / Real.log (n : ℝ)) +
          (Ple / Real.log (n : ℝ) - L)| := by ring_nf
    _ ≤ |(1 / Real.log (n : ℝ)) * Plt - Ple / Real.log (n : ℝ)| +
          |Ple / Real.log (n : ℝ) - L| := abs_add_le _ _
    _ ≤ M / Real.log (n : ℝ) + C / Real.log (n : ℝ) := add_le_add hdiff hC_n
    _ = (C + M) / Real.log (n : ℝ) := by ring

/-- **Positive-sign Mertens product limit (strict `< n` cutoff)**:
$\frac{1}{\log n} \prod_{p < n,\, p\text{ prime}} (1 + 1 / p) \to \frac{6 e^\gamma}{\pi^2}$
as $n \to \infty$. -/
theorem tendsto_prod_prime_lt_one_add_inv_div_log :
    Tendsto (fun n : ℕ ↦
        (1 / Real.log (n : ℝ)) * ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ)))
      atTop (𝓝 (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_prod_prime_lt_one_add_inv_div_log_sub_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_tend : Tendsto (fun n : ℕ ↦ C / Real.log (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs]
  exact hC n hn

/-- Concrete non-vacuity evaluation of the strict positive-sign Mertens product at $n = 6$:
the primes below $6$ are $\{2, 3, 5\}$ and $\prod_{p < 6} (1 + 1 / p) = 12 / 5$. -/
theorem prod_prime_lt_six_one_add_inv :
    ∏ p ∈ (range 6).filter Nat.Prime, (1 + 1 / (p : ℝ)) = 12 / 5 := by
  have hset : (range 6).filter Nat.Prime = {2, 3, 5} := by decide
  rw [hset]
  norm_num

end PositiveMertensProduct

/-! ### Logarithmic Inversion to the Euler--Mascheroni Constant -/

section LogarithmicInversion

private lemma abs_log_le_two_mul_abs_sub_one {u : ℝ} (hu : 1 / 2 ≤ u) :
    |Real.log u| ≤ 2 * |u - 1| := by
  have hu_pos : 0 < u := by linarith
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hu_pos
    have h2 : 1 - u⁻¹ = (u - 1) / u := by field_simp
    have h3 : -((u - 1) / u) ≤ 2 * |u - 1| := by
      calc -((u - 1) / u) = -(u - 1) / u := by ring
        _ ≤ |u - 1| / u :=
            div_le_div_of_nonneg_right (neg_le_abs (u - 1)) hu_pos.le
        _ ≤ |u - 1| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hu
        _ = 2 * |u - 1| := by ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hu_pos
    have h2 : u - 1 ≤ |u - 1| := le_abs_self (u - 1)
    have h3 : |u - 1| ≤ 2 * |u - 1| := by linarith [abs_nonneg (u - 1)]
    linarith

/-- Strict positivity of the logarithm argument
$\frac{\pi^2}{6 \log n} \prod_{p < n} (1 + 1 / p)$ for every integer $n \ge 2$, guaranteeing
that the logarithmic Mertens formula avoids the totalized `Real.log 0 = 0` branch. -/
theorem pi_sq_div_six_mul_prod_prime_lt_one_add_inv_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
      ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ)) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hprod_pos : 0 < ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ)) :=
    prod_pos fun p _ ↦ by positivity
  exact mul_pos (div_pos (by positivity) (by positivity)) hprod_pos

/-- **Logarithmic Mertens limit for the Euler--Mascheroni constant**:
$\log\!\left(\frac{\pi^2}{6 \log n} \prod_{p < n} (1 + 1 / p)\right) \to \gamma$ as
$n \to \infty$. -/
theorem tendsto_log_pi_sq_div_six_mul_prod_prime_lt_one_add_inv_div_log :
    Tendsto (fun n : ℕ ↦
        Real.log (Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
          ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  have hmul := tendsto_const_nhds (x := Real.pi ^ 2 / 6) |>.mul
    tendsto_prod_prime_lt_one_add_inv_div_log
  have hlim : Real.pi ^ 2 / 6 * (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2) =
      Real.exp Real.eulerMascheroniConstant := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  rw [hlim] at hmul
  have harg :
      Tendsto (fun n : ℕ ↦
          Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
            ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ)))
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
    hmul.congr fun n ↦ by ring
  have hlog := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp harg
  simpa only [Function.comp_def, Real.log_exp] using hlog

/-- **Quantitative logarithmic Mertens bound for $\gamma$**: there exists $C > 0$ such that for
all natural numbers $n \ge 2$,
$\left|\log\!\left(\frac{\pi^2}{6 \log n} \prod_{p < n} (1 + 1 / p)\right) - \gamma\right| \le
\frac{C}{\log n}$. -/
theorem exists_abs_log_pi_sq_div_six_mul_prod_prime_lt_sub_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |Real.log (Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
          ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))) -
          Real.eulerMascheroniConstant| ≤ C / Real.log (n : ℝ) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_prod_prime_lt_one_add_inv_div_log_sub_le
  set a : ℕ → ℝ := fun n ↦
    Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
      ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))
  set E : ℝ := Real.exp Real.eulerMascheroniConstant
  have hE_pos : 0 < E := Real.exp_pos _
  have ha_tend : Tendsto (fun n : ℕ ↦ a n / E) atTop (𝓝 1) := by
    have hmul := tendsto_const_nhds (x := Real.pi ^ 2 / 6) |>.mul
      tendsto_prod_prime_lt_one_add_inv_div_log
    have hlim : Real.pi ^ 2 / 6 * (6 * E / Real.pi ^ 2) = E := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    rw [hlim] at hmul
    have harg : Tendsto a atTop (𝓝 E) := hmul.congr fun n ↦ by dsimp only [a]; ring
    simpa only [div_self hE_pos.ne'] using harg.div_const E
  have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ a n / E :=
    ha_tend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set C_tail : ℝ := 2 * (Real.pi ^ 2 / 6 * C₁) / E
  have hC_tail_pos : 0 < C_tail := by positivity
  set C_head : ℝ := ∑ k ∈ Ico 2 N₀,
    |Real.log (a k) - Real.eulerMascheroniConstant| * Real.log (k : ℝ)
  refine ⟨max C_tail C_head, lt_of_lt_of_le hC_tail_pos (le_max_left _ _), fun n hn ↦ ?_⟩
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases lt_or_ge n N₀ with hlt | hge
  · have hmem : n ∈ Ico 2 N₀ := mem_Ico.mpr ⟨hn, hlt⟩
    have hle_sum : |Real.log (a n) - Real.eulerMascheroniConstant| * Real.log (n : ℝ) ≤ C_head :=
      single_le_sum
        (f := fun k ↦ |Real.log (a k) - Real.eulerMascheroniConstant| * Real.log (k : ℝ))
        (fun k hk ↦ by
          have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
          exact mul_nonneg (abs_nonneg _)
            (Real.log_pos (by exact_mod_cast (by omega : 1 < k) : (1 : ℝ) < k)).le)
        hmem
    rw [le_div_iff₀ hlogn_pos]
    exact hle_sum.trans (le_max_right _ _)
  · have ha_pos : 0 < a n := pi_sq_div_six_mul_prod_prime_lt_one_add_inv_pos hn
    have hlog_sub : Real.log (a n) - Real.eulerMascheroniConstant = Real.log (a n / E) := by
      rw [Real.log_div ha_pos.ne' hE_pos.ne', Real.log_exp]
    rw [hlog_sub]
    have hlog_bound := abs_log_le_two_mul_abs_sub_one (hN₀ n hge)
    have hu_sub : a n / E - 1 = (a n - E) / E := by field_simp
    have ha_sub : a n - E =
        Real.pi ^ 2 / 6 *
          ((1 / Real.log (n : ℝ)) * (∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))) -
            6 * E / Real.pi ^ 2) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      dsimp only [a]
      field_simp
    have ha_err : |a n - E| ≤ (Real.pi ^ 2 / 6 * C₁) / Real.log (n : ℝ) := by
      rw [ha_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 6)]
      calc Real.pi ^ 2 / 6 *
            |(1 / Real.log (n : ℝ)) * (∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))) -
              6 * E / Real.pi ^ 2|
          ≤ Real.pi ^ 2 / 6 * (C₁ / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hC₁ n hn) (by positivity)
        _ = (Real.pi ^ 2 / 6 * C₁) / Real.log (n : ℝ) := by ring
    calc |Real.log (a n / E)|
        ≤ 2 * |a n / E - 1| := hlog_bound
      _ = 2 * (|a n - E| / E) := by rw [hu_sub, abs_div, abs_of_pos hE_pos]
      _ ≤ 2 * (((Real.pi ^ 2 / 6 * C₁) / Real.log (n : ℝ)) / E) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha_err hE_pos.le) zero_le_two
      _ = C_tail / Real.log (n : ℝ) := by dsimp only [C_tail]; ring
      _ ≤ max C_tail C_head / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hlogn_pos.le

/-- **Big-$O$ logarithmic Mertens convergence rate**:
$\log\!\left(\frac{\pi^2}{6 \log n} \prod_{p < n} (1 + 1 / p)\right) - \gamma =
O\!\left(\frac{1}{\log n}\right)$ as $n \to \infty$. -/
theorem isBigO_log_pi_sq_div_six_mul_prod_prime_lt_sub_eulerMascheroniConstant :
    (fun n : ℕ ↦
        Real.log (Real.pi ^ 2 / (6 * Real.log (n : ℝ)) *
          ∏ p ∈ (range n).filter Nat.Prime, (1 + 1 / (p : ℝ))) -
          Real.eulerMascheroniConstant) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_log_pi_sq_div_six_mul_prod_prime_lt_sub_le
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlogn_pos), mul_one_div]
  exact hC n hn

end LogarithmicInversion

end EulerProduct
