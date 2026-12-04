module

public import PaperLib.NumberTheory.EulerProduct.MeisselMertens

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Generalized Truncated Mertens Products and the Generalized Mertens Third Theorem

This module develops generalized prime logarithmic defects, generalized truncated Mertens Euler
products, and the generalized Mertens third theorem:
* the all-domain logarithmic Taylor remainder upper bound
  $-\log(1 - u) - u \le u^2 / (1 - u)$ for every $u < 1$ (complementing
  `Real.neg_log_one_sub_sub_nonneg` and the $0 \le u < 1$ bound `Real.neg_log_one_sub_sub_le`),
  together with `EulerProduct.mertensLogDefect` and its summability for every $b \in \mathbb{R}$;
* the generalized truncated Mertens Euler product
  `EulerProduct.mertensGenProd` $P_b(x) = \prod_{b < p \le \lfloor x \rfloor} (1 - b / p)$,
  its positivity, reciprocal product representation, and classical $b = 1$ specializations;
* the asymptotic base constant `EulerProduct.mertensGenConst` $c(b) > 0$ (satisfying
  $c(0) = e^{-B}$ and $c(1) = e^{-\gamma}$), the generalized Mertens third theorem limits
  $P_b(x) (\log x)^b \to c(b)^b$ and $P_b(x)^{-1} / (\log x)^b \to c(b)^{-b}$ for $b > 0$,
  quantitative $O(1 / \log x)$ error bounds on $[2, \infty)$, and classical $b = 1$ corollaries.

## Main declarations

- `EulerProduct.neg_log_one_sub_sub_le`, `EulerProduct.mertensLogDefect`,
  `EulerProduct.mertensLogDefect_one_eq_primeLogDefect`, `EulerProduct.mertensLogDefect_nonneg`,
  `EulerProduct.summable_mertensLogDefect`
- `EulerProduct.mertensGenProd`, `EulerProduct.mertensGenProd_pos`,
  `EulerProduct.inv_mertensGenProd_eq_prod_div_sub`,
  `EulerProduct.mertensGenProd_one_eq_prod_prime`,
  `EulerProduct.inv_mertensGenProd_one_eq_prod_prime_div_sub_one`
- `EulerProduct.mertensGenConst`, `EulerProduct.mertensGenConst_pos`,
  `EulerProduct.mertensGenConst_one`, `EulerProduct.inv_mertensGenConst_one`
- `EulerProduct.tendsto_mertensGenProd_mul_rpow_log`,
  `EulerProduct.tendsto_inv_mertensGenProd_div_rpow_log`,
  `EulerProduct.exists_abs_mertensGenProd_mul_rpow_log_sub_le`,
  `EulerProduct.exists_abs_inv_mertensGenProd_div_rpow_log_sub_le`
- `EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log`,
  `EulerProduct.tendsto_prod_prime_div_sub_one_div_log`,
  `EulerProduct.exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le`,
  `EulerProduct.exists_abs_prod_prime_div_sub_one_div_log_sub_le`
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace EulerProduct

/-! ### Logarithmic Taylor Remainder Bounds and Generalized Prime Defect Series -/

section LogRemainderAndDefect

/-- Quadratic Taylor remainder upper bound $-\log(1 - u) - u \le u^2 / (1 - u)$ valid for every
real number $u < 1$ (including $u < 0$). -/
theorem neg_log_one_sub_sub_le {u : ℝ} (hu : u < 1) :
    -Real.log (1 - u) - u ≤ u ^ 2 / (1 - u) := by
  have hpos : 0 < 1 - u := sub_pos.mpr hu
  have h1 := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : 1 - (1 - u)⁻¹ = -u / (1 - u) := by field_simp; ring
  have h3 : -(-u / (1 - u)) - u = u ^ 2 / (1 - u) := by field_simp; ring
  linarith

/-- The generalized prime logarithmic defect $\delta_b(p) = -\log(1 - b / p) - b / p$ supported on
primes $p > b$, extended by $0$ when $p$ is not prime or $p \le b$. -/
noncomputable def mertensLogDefect (b : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ b < (p : ℝ) then -Real.log (1 - b / (p : ℝ)) - b / (p : ℝ) else 0

/-- Defining equation for `EulerProduct.mertensLogDefect`. -/
lemma mertensLogDefect_def (b : ℝ) (p : ℕ) :
    mertensLogDefect b p =
      if p.Prime ∧ b < (p : ℝ) then -Real.log (1 - b / (p : ℝ)) - b / (p : ℝ) else 0 := rfl

/-- Evaluation of `EulerProduct.mertensLogDefect` at a prime $p$ satisfying $b < p$. -/
@[simp, grind =]
lemma mertensLogDefect_of_prime_of_lt {b : ℝ} {p : ℕ} (hp : p.Prime) (hbp : b < (p : ℝ)) :
    mertensLogDefect b p = -Real.log (1 - b / (p : ℝ)) - b / (p : ℝ) :=
  ite_eq_left ⟨hp, hbp⟩

/-- Evaluation of `EulerProduct.mertensLogDefect` at a non-prime natural number $p$. -/
@[simp, grind =]
lemma mertensLogDefect_of_not_prime (b : ℝ) {p : ℕ} (hp : ¬ p.Prime) :
    mertensLogDefect b p = 0 :=
  ite_eq_right fun h ↦ hp h.1

/-- `EulerProduct.mertensLogDefect` vanishes whenever $p \le b$. -/
@[simp, grind =]
lemma mertensLogDefect_of_le {b : ℝ} {p : ℕ} (hpb : (p : ℝ) ≤ b) :
    mertensLogDefect b p = 0 :=
  ite_eq_right fun h ↦ h.2.not_ge hpb

/-- `EulerProduct.mertensLogDefect` vanishes at $p = 0$. -/
@[simp, grind =]
lemma mertensLogDefect_zero_right (b : ℝ) : mertensLogDefect b 0 = 0 :=
  mertensLogDefect_of_not_prime b Nat.not_prime_zero

/-- `EulerProduct.mertensLogDefect` vanishes at $p = 1$. -/
@[simp, grind =]
lemma mertensLogDefect_one_right (b : ℝ) : mertensLogDefect b 1 = 0 :=
  mertensLogDefect_of_not_prime b Nat.not_prime_one

/-- At $b = 0$, `EulerProduct.mertensLogDefect` vanishes identically on `ℕ`. -/
@[simp, grind =]
lemma mertensLogDefect_zero_left (p : ℕ) : mertensLogDefect 0 p = 0 := by
  simp only [mertensLogDefect_def, zero_div, sub_zero, Real.log_one, neg_zero, ite_self]

/-- At $b = 1$, `EulerProduct.mertensLogDefect` coincides with the classical prime logarithmic
defect `EulerProduct.primeLogDefect`. -/
lemma mertensLogDefect_one_eq_primeLogDefect (p : ℕ) :
    mertensLogDefect 1 p = primeLogDefect p := by
  by_cases hp : p.Prime
  · have h1p : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    rw [mertensLogDefect_of_prime_of_lt hp h1p, primeLogDefect_apply_of_prime hp]
  · rw [mertensLogDefect_of_not_prime 1 hp, primeLogDefect_apply_of_not_prime hp]

/-- For every $b \in \mathbb{R}$ and $p \in \mathbb{N}$, `mertensLogDefect b p` is nonnegative. -/
theorem mertensLogDefect_nonneg (b : ℝ) (p : ℕ) : 0 ≤ mertensLogDefect b p := by
  rw [mertensLogDefect_def]
  split_ifs with h
  · exact Real.neg_log_one_sub_sub_nonneg ((div_lt_one (Nat.cast_pos.mpr h.1.pos)).mpr h.2)
  · exact le_rfl

/-- Strict positivity witness: `mertensLogDefect 1 2 > 0`. -/
theorem mertensLogDefect_one_two_pos : 0 < mertensLogDefect 1 2 := by
  rw [mertensLogDefect_one_eq_primeLogDefect]
  exact primeLogDefect_two_pos

private lemma mertensLogDefect_le_two_mul_div_sq {b : ℝ} {p : ℕ}
    (hp : p.Prime) (h2b : 2 * b < (p : ℝ)) :
    mertensLogDefect b p ≤ 2 * b ^ 2 * (1 / (p : ℝ) ^ 2) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hbp : b < (p : ℝ) := by linarith
  rw [mertensLogDefect_of_prime_of_lt hp hbp]
  have hu : b / (p : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hp_pos zero_lt_two]; linarith
  have h_ub := neg_log_one_sub_sub_le (hu.trans (by norm_num : (1 / 2 : ℝ) < 1))
  have h_denom : 1 / 2 ≤ 1 - b / (p : ℝ) := by linarith
  have h_div : (b / (p : ℝ)) ^ 2 / (1 - b / (p : ℝ)) ≤ (b / (p : ℝ)) ^ 2 / (1 / 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h_denom
  have h_alg : (b / (p : ℝ)) ^ 2 / (1 / 2) = 2 * b ^ 2 * (1 / (p : ℝ) ^ 2) := by ring
  linarith

/-- For every real parameter $b \in \mathbb{R}$, the generalized prime logarithmic defect series
`∑' p, mertensLogDefect b p` is summable. -/
theorem summable_mertensLogDefect (b : ℝ) : Summable (mertensLogDefect b) := by
  let N₀ : ℕ := max 2 (⌈2 * b⌉₊ + 1)
  have h_dom : Summable (fun p : ℕ ↦ 2 * b ^ 2 * (if p.Prime then 1 / (p : ℝ) ^ 2 else 0)) :=
    summable_prime_one_div_sq.mul_left (2 * b ^ 2)
  refine h_dom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop N₀] with p hpN₀
  rw [Real.norm_eq_abs, abs_of_nonneg (mertensLogDefect_nonneg b p)]
  split_ifs with hp
  · have hle : ⌈2 * b⌉₊ + 1 ≤ p := (le_max_right 2 _).trans hpN₀
    have hceil : 2 * b ≤ (⌈2 * b⌉₊ : ℝ) := Nat.le_ceil (2 * b)
    have hcast : (⌈2 * b⌉₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hle
    exact mertensLogDefect_le_two_mul_div_sq hp (by linarith)
  · rw [mertensLogDefect_of_not_prime b hp, mul_zero]

end LogRemainderAndDefect

/-! ### Generalized Truncated Mertens Euler Product -/

section MertensGenProd

/-- The generalized truncated Mertens Euler product
$P_b(x) = \prod_{1 \le p \le \lfloor x \rfloor,\, p\text{ prime},\, b < p} (1 - b / p)$
for arbitrary real parameters $b, x \in \mathbb{R}$. -/
noncomputable def mertensGenProd (b x : ℝ) : ℝ :=
  ∏ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), (1 - b / (p : ℝ))

/-- Evaluation of `EulerProduct.mertensGenProd` as a finite product over primes in
`Icc 1 ⌊x⌋₊` strictly exceeding `b`. -/
@[simp, grind =]
lemma mertensGenProd_apply (b x : ℝ) :
    mertensGenProd b x =
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), (1 - b / (p : ℝ)) := rfl

/-- Function-level defining equation for `EulerProduct.mertensGenProd`. -/
lemma mertensGenProd_def :
    mertensGenProd = fun b x : ℝ ↦
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), (1 - b / (p : ℝ)) := rfl

/-- Whenever $x < 2$, there are no primes in $[1, \lfloor x \rfloor]$, so
`mertensGenProd b x = 1`. -/
theorem mertensGenProd_of_lt_two (b : ℝ) {x : ℝ} (hx : x < 2) :
    mertensGenProd b x = 1 := by
  rw [mertensGenProd_apply]
  refine prod_eq_one fun p hp ↦ False.elim ?_
  rcases mem_filter.mp hp with ⟨hpIcc, hp_prime, _⟩
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hle : p ≤ ⌊x⌋₊ := (mem_Icc.mp hpIcc).2
  rcases le_or_gt 0 x with hx0 | hx0
  · have h2x : (2 : ℝ) ≤ x :=
      (by exact_mod_cast hp2.trans hle : (2 : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx0)
    linarith
  · rw [Nat.floor_of_nonpos hx0.le] at hle; omega

/-- At $b = 0$, every factor equals $1$, so `mertensGenProd 0 x = 1` for all $x \in \mathbb{R}$. -/
theorem mertensGenProd_zero_left (x : ℝ) : mertensGenProd 0 x = 1 := by
  rw [mertensGenProd_apply]
  exact prod_eq_one fun _ _ ↦ by simp only [zero_div, sub_zero]

/-- For all $b, x \in \mathbb{R}$, `mertensGenProd b x` is strictly positive. -/
theorem mertensGenProd_pos (b x : ℝ) : 0 < mertensGenProd b x := by
  rw [mertensGenProd_apply]
  refine prod_pos fun p hp ↦ ?_
  rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
  have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
  linarith

/-- For all $b, x \in \mathbb{R}$, `mertensGenProd b x` is nonzero. -/
theorem mertensGenProd_ne_zero (b x : ℝ) : mertensGenProd b x ≠ 0 :=
  (mertensGenProd_pos b x).ne'

/-- Reciprocal formula `(mertensGenProd b x)⁻¹ = ∏_{b < p ≤ ⌊x⌋₊} p / (p - b)`. -/
theorem inv_mertensGenProd_eq_prod_div_sub (b x : ℝ) :
    (mertensGenProd b x)⁻¹ =
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
        ((p : ℝ) / ((p : ℝ) - b)) := by
  rw [mertensGenProd_apply, ← prod_inv_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hsub_pos : (0 : ℝ) < (p : ℝ) - b := sub_pos.mpr hbp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hsub_ne : (p : ℝ) - b ≠ 0 := hsub_pos.ne'
  field_simp

private lemma filter_prime_and_one_lt (N : ℕ) :
    (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (1 : ℝ) < (p : ℝ)) = (Icc 1 N).filter Nat.Prime := by
  ext p
  simp only [mem_filter]
  exact ⟨fun ⟨h1, hp, _⟩ ↦ ⟨h1, hp⟩, fun ⟨h1, hp⟩ ↦ ⟨h1, hp, by exact_mod_cast hp.one_lt⟩⟩

/-- At $b = 1$, every prime $p \ge 2$ satisfies $1 < p$, so `mertensGenProd 1 x` equals the
classical truncated prime Euler product $\prod_{p \le \lfloor x \rfloor} (1 - 1 / p)$. -/
theorem mertensGenProd_one_eq_prod_prime (x : ℝ) :
    mertensGenProd 1 x = ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  rw [mertensGenProd_apply, filter_prime_and_one_lt]

/-- At $b = 1$, `(mertensGenProd 1 x)⁻¹` equals $\prod_{p \le \lfloor x \rfloor} p / (p - 1)$. -/
theorem inv_mertensGenProd_one_eq_prod_prime_div_sub_one (x : ℝ) :
    (mertensGenProd 1 x)⁻¹ =
      ∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) := by
  rw [inv_mertensGenProd_eq_prod_div_sub, filter_prime_and_one_lt]

/-- Concrete evaluation at $(b, x) = (1, 3)$: `mertensGenProd 1 3 = (1 - 1/2)(1 - 1/3) = 1 / 3`. -/
theorem mertensGenProd_one_three : mertensGenProd 1 3 = 1 / 3 := by
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hset : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  rw [mertensGenProd_one_eq_prod_prime, hfl, hset, prod_pair (by decide)]
  norm_num

/-- Non-triviality witness: `mertensGenProd 1 3 < 1`. -/
theorem mertensGenProd_one_three_lt_one : mertensGenProd 1 3 < 1 := by
  rw [mertensGenProd_one_three]
  norm_num

end MertensGenProd

/-! ### Generalized Mertens Constant and Logarithmic Error Estimate -/

section MertensGenConst

/-- The strictly positive base constant $c(b)$ in the generalized Mertens third theorem, defined by
$c(0) = e^{-B}$ and $c(b) = \exp\bigl(\sum_{p \le \lfloor b \rfloor} 1/p - B -
b^{-1} \sum_{p=0}^\infty \delta_b(p)\bigr)$ for $b \ne 0$, where $B$ is
`EulerProduct.meisselMertensConstant`. -/
noncomputable def mertensGenConst (b : ℝ) : ℝ :=
  if b = 0 then Real.exp (-meisselMertensConstant)
  else Real.exp ((∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
    meisselMertensConstant - (∑' p : ℕ, mertensLogDefect b p) / b)

/-- Defining equation for `EulerProduct.mertensGenConst`. -/
lemma mertensGenConst_def (b : ℝ) :
    mertensGenConst b =
      if b = 0 then Real.exp (-meisselMertensConstant)
      else Real.exp ((∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        meisselMertensConstant - (∑' p : ℕ, mertensLogDefect b p) / b) := rfl

/-- Evaluation of `EulerProduct.mertensGenConst` at $b = 0$: `mertensGenConst 0 = exp (-B)`. -/
@[simp, grind =]
lemma mertensGenConst_zero : mertensGenConst 0 = Real.exp (-meisselMertensConstant) :=
  ite_eq_left rfl

/-- Evaluation of `EulerProduct.mertensGenConst` at any $b \ne 0$. -/
@[simp, grind =]
lemma mertensGenConst_of_ne_zero {b : ℝ} (hb : b ≠ 0) :
    mertensGenConst b =
      Real.exp ((∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
        meisselMertensConstant - (∑' p : ℕ, mertensLogDefect b p) / b) :=
  ite_eq_right hb

/-- For every $b \in \mathbb{R}$, `mertensGenConst b` is strictly positive. -/
theorem mertensGenConst_pos (b : ℝ) : 0 < mertensGenConst b := by
  rw [mertensGenConst_def]
  split_ifs <;> exact Real.exp_pos _

/-- For every $b \in \mathbb{R}$, `mertensGenConst b` is nonzero. -/
theorem mertensGenConst_ne_zero (b : ℝ) : mertensGenConst b ≠ 0 :=
  (mertensGenConst_pos b).ne'

/-- At $b = 1$, `mertensGenConst 1 = exp (-γ)`, where `γ` is the Euler–Mascheroni constant. -/
theorem mertensGenConst_one :
    mertensGenConst 1 = Real.exp (-Real.eulerMascheroniConstant) := by
  rw [mertensGenConst_of_ne_zero one_ne_zero]
  have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  have hempty : (Icc 1 1).filter Nat.Prime = ∅ := by decide
  have htsum : (∑' p : ℕ, mertensLogDefect 1 p) = ∑' p : ℕ, primeLogDefect p :=
    tsum_congr mertensLogDefect_one_eq_primeLogDefect
  rw [hfl, hempty, sum_empty, htsum, div_one]
  congr 1
  linarith [meisselMertensConstant_add_tsum_primeLogDefect]

/-- At $b = 1$, `(mertensGenConst 1)⁻¹ = exp γ`. -/
theorem inv_mertensGenConst_one :
    (mertensGenConst 1)⁻¹ = Real.exp Real.eulerMascheroniConstant := by
  rw [mertensGenConst_one, ← Real.exp_neg, neg_neg]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma mertensLogDefect_le_two_mul_sq {b x : ℝ} (hx_pos : 0 < x) (hx_2b : 2 * b ≤ x)
    {p : ℕ} (hp_gt : ⌊x⌋₊ < p) :
    mertensLogDefect b p ≤
      2 * b ^ 2 * (if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0) := by
  have hxp : x < (p : ℝ) := (Nat.floor_lt hx_pos.le).mp hp_gt
  split_ifs with hpx
  · exact mertensLogDefect_le_two_mul_div_sq hpx.1 (hx_2b.trans_lt hxp)
  · have hnp : ¬ p.Prime := fun hp ↦ hpx ⟨hp, hxp⟩
    rw [mertensLogDefect_of_not_prime b hnp, mul_zero]

private lemma abs_sum_mertensLogDefect_sub_tsum_le {b x : ℝ}
    (hx_e : Real.exp 1 < x) (hx_2b : 2 * b ≤ x) :
    |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
        (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
      ∑' p : ℕ, mertensLogDefect b p| ≤
      8 * b ^ 2 * Real.log 4 / (x * Real.log x) := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_e
  have h_sum_eq :
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
        (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ)) =
      ∑ p ∈ range (⌊x⌋₊ + 1), mertensLogDefect b p := by
    have h_zero : ∑ p ∈ range (⌊x⌋₊ + 1) \
        (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), mertensLogDefect b p = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      rcases mem_sdiff.mp hp with ⟨hp_range, hp_not⟩
      rw [mem_range] at hp_range
      rw [mertensLogDefect_def]
      split_ifs with hpb
      · exact False.elim (hp_not (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpb.1.one_le, by omega⟩, hpb⟩))
      · rfl
    have h_sub : (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)) ⊆ range (⌊x⌋₊ + 1) := by
      intro p hp; rw [mem_filter, mem_Icc] at hp; rw [mem_range]; omega
    rw [← sum_sdiff h_sub, h_zero, zero_add]
    refine sum_congr rfl fun p hp ↦ ?_
    have hpb := (mem_filter.mp hp).2
    exact (mertensLogDefect_of_prime_of_lt hpb.1 hpb.2).symm
  rw [h_sum_eq]
  set M := ⌊x⌋₊ + 1
  have hsum := summable_mertensLogDefect b
  have hsplit := hsum.sum_add_tsum_nat_add M
  have hdiff : (∑ p ∈ range M, mertensLogDefect b p) - (∑' p : ℕ, mertensLogDefect b p) =
      -(∑' k : ℕ, mertensLogDefect b (k + M)) := by linarith
  have hshift : Summable (fun k : ℕ ↦ mertensLogDefect b (k + M)) :=
    (summable_nat_add_iff M).mpr hsum
  have h_tail_nn : 0 ≤ ∑' k : ℕ, mertensLogDefect b (k + M) :=
    tsum_nonneg fun k ↦ mertensLogDefect_nonneg b (k + M)
  rw [hdiff, abs_neg, abs_of_nonneg h_tail_nn]
  let g : ℕ → ℝ := fun p ↦ if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0
  have hg_sum : Summable g := summable_prime_gt_one_div_sq x
  have hg_shift : Summable (fun k : ℕ ↦ g (k + M)) := (summable_nat_add_iff M).mpr hg_sum
  have h_step1 : (∑' k : ℕ, mertensLogDefect b (k + M)) ≤
      2 * b ^ 2 * ∑' k : ℕ, g (k + M) := by
    rw [← tsum_mul_left]
    exact hshift.tsum_le_tsum
      (fun k ↦ mertensLogDefect_le_two_mul_sq hx_pos hx_2b (by omega : ⌊x⌋₊ < k + M))
      (hg_shift.mul_left (2 * b ^ 2))
  have h_step2 : (∑' k : ℕ, g (k + M)) ≤ 4 * Real.log 4 / (x * Real.log x) := by
    have h_full := hg_sum.sum_add_tsum_nat_add M
    have h_fin_nn : 0 ≤ ∑ p ∈ range M, g p :=
      sum_nonneg fun p _ ↦ by dsimp only [g]; split_ifs <;> positivity
    have h_le : (∑' k : ℕ, g (k + M)) ≤ ∑' p : ℕ, g p := by linarith
    exact h_le.trans (tsum_prime_gt_one_div_sq_le hx_e)
  calc (∑' k : ℕ, mertensLogDefect b (k + M))
      ≤ 2 * b ^ 2 * (4 * Real.log 4 / (x * Real.log x)) :=
        h_step1.trans (mul_le_mul_of_nonneg_left h_step2 (by positivity))
    _ = 8 * b ^ 2 * Real.log 4 / (x * Real.log x) := by ring

private lemma abs_log_mertensGenProd_mul_rpow_sub_le {b x : ℝ} (hb : 0 < b)
    (hx : max (Real.exp 1) (2 * b) < x) :
    |Real.log (mertensGenProd b x * (Real.log x) ^ b) -
        Real.log ((mertensGenConst b) ^ b)| ≤
      (15 * b + 8 * b ^ 2 * Real.log 4) / Real.log x := by
  have hx_e : Real.exp 1 < x := (le_max_left _ _).trans_lt hx
  have hx_2b : 2 * b ≤ x := ((le_max_right _ _).trans_lt hx).le
  have hx2 : 2 ≤ x := (two_lt_exp_one.trans hx_e).le
  have hbx : b ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hprod_pos : 0 < mertensGenProd b x := mertensGenProd_pos b x
  have hrpow_pos : 0 < (Real.log x) ^ b := Real.rpow_pos_of_pos hlogx_pos b
  rw [Real.log_mul hprod_pos.ne' hrpow_pos.ne', Real.log_rpow hlogx_pos,
    Real.log_rpow (mertensGenConst_pos b), mertensGenConst_of_ne_zero hb.ne', Real.log_exp]
  have h_log_prod :
      Real.log (mertensGenProd b x) =
        -(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
            (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
          b * ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), (1 / (p : ℝ)) := by
    rw [mertensGenProd_apply]
    have h_nz : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
        1 - b / (p : ℝ) ≠ 0 := by
      intro p hp
      rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
      have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
      linarith
    rw [Real.log_prod h_nz, mul_sum]
    have h_congr : ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
          Real.log (1 - b / (p : ℝ)) =
        ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
          (-(-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ)) - b * (1 / (p : ℝ))) :=
      sum_congr rfl fun _ _ ↦ by ring
    rw [h_congr, sum_sub_distrib, sum_neg_distrib]
  have h_filter_split :
      ∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)), (1 / (p : ℝ)) =
        (∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          ∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ)) := by
    have h_sub : (Icc 1 ⌊b⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊x⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hbx)⟩, hp.2⟩
    rw [← sum_sdiff_eq_sub h_sub]
    have h_sets :
        (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)) =
          (Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Icc 1 ⌊b⌋₊).filter Nat.Prime := by
      apply Finset.ext
      intro p
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, hp, hbp⟩ ↦
          ⟨⟨⟨h1, h2⟩, hp⟩, fun ⟨⟨_, hpb⟩, _⟩ ↦ by linarith [(Nat.le_floor_iff hb.le).mp hpb]⟩,
        fun ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, hp, by
          by_contra! hpb
          exact hnot ⟨⟨h1, (Nat.le_floor_iff hb.le).mpr hpb⟩, hp⟩⟩⟩
    rw [h_sets]
  rw [h_log_prod, h_filter_split]
  have h_cancel :
      b * ((∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) - meisselMertensConstant -
          (∑' p : ℕ, mertensLogDefect b p) / b) =
        b * (∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          b * meisselMertensConstant - ∑' p : ℕ, mertensLogDefect b p := by
    have hb_ne : b ≠ 0 := hb.ne'
    field_simp
  rw [h_cancel]
  have h_alg :
      (-(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
            (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
          b * ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
            ∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) +
          b * Real.log (Real.log x)) -
        (b * (∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          b * meisselMertensConstant - ∑' p : ℕ, mertensLogDefect b p) =
      -((∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
            (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
          ∑' p : ℕ, mertensLogDefect b p) -
        b * ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log x) - meisselMertensConstant) := by ring
  rw [h_alg]
  have h_err1 := abs_sum_mertensLogDefect_sub_tsum_le hx_e hx_2b
  have h_err1' : 8 * b ^ 2 * Real.log 4 / (x * Real.log x) ≤
      8 * b ^ 2 * Real.log 4 / Real.log x := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) hlogx_pos) hlogx_pos]
    have hnn : 0 ≤ 8 * b ^ 2 * Real.log 4 * Real.log x := by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity
    nlinarith
  have h_err2 : |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
      Real.log (Real.log x) - meisselMertensConstant| ≤ 15 / Real.log x := by
    rw [← Nat.primesLE_eq_filter_Icc_one, ← mertensSecondSum_eq]
    exact abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hx2
  calc |-((∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
              (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
            ∑' p : ℕ, mertensLogDefect b p) -
          b * ((∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
            Real.log (Real.log x) - meisselMertensConstant)|
      ≤ |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
            (-Real.log (1 - b / (p : ℝ)) - b / (p : ℝ))) -
          ∑' p : ℕ, mertensLogDefect b p| +
        b * |(∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 / (p : ℝ))) -
          Real.log (Real.log x) - meisselMertensConstant| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos hb]
    _ ≤ 8 * b ^ 2 * Real.log 4 / Real.log x + b * (15 / Real.log x) :=
        add_le_add (h_err1.trans h_err1') (mul_le_mul_of_nonneg_left h_err2 hb.le)
    _ = (15 * b + 8 * b ^ 2 * Real.log 4) / Real.log x := by ring

end MertensGenConst

/-! ### Generalized Mertens Third Theorem and Classical Specializations -/

section GeneralizedMertensThird

/-- **Generalized Mertens third theorem (limit form)**: for every real parameter $b > 0$,
`mertensGenProd b x * (log x) ^ b` converges to `(mertensGenConst b) ^ b` as $x \to \infty$. -/
theorem tendsto_mertensGenProd_mul_rpow_log {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ mertensGenProd b x * (Real.log x) ^ b)
      atTop (𝓝 ((mertensGenConst b) ^ b)) := by
  have h_log : Tendsto (fun x : ℝ ↦ Real.log (mertensGenProd b x * (Real.log x) ^ b))
      atTop (𝓝 (Real.log ((mertensGenConst b) ^ b))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_tend : Tendsto (fun x : ℝ ↦ (15 * b + 8 * b ^ 2 * Real.log 4) / Real.log x)
        atTop (𝓝 0) :=
      (tendsto_const_nhds (x := 15 * b + 8 * b ^ 2 * Real.log 4)).div_atTop Real.tendsto_log_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h_tend
    filter_upwards [eventually_gt_atTop (max (Real.exp 1) (2 * b))] with x hx
    rw [Real.norm_eq_abs]
    exact abs_log_mertensGenProd_mul_rpow_sub_le hb hx
  have h_exp := (Real.continuous_exp.tendsto _).comp h_log
  rw [Real.exp_log (Real.rpow_pos_of_pos (mertensGenConst_pos b) b)] at h_exp
  refine h_exp.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  dsimp only [Function.comp_apply]
  exact Real.exp_log (mul_pos (mertensGenProd_pos b x)
    (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) b))

/-- **Reciprocal generalized Mertens third theorem (limit form)**: for every real parameter $b > 0$,
`(mertensGenProd b x)⁻¹ / (log x) ^ b` converges to `(mertensGenConst b) ^ (-b)` as
$x \to \infty$. -/
theorem tendsto_inv_mertensGenProd_div_rpow_log {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (mertensGenProd b x)⁻¹ / (Real.log x) ^ b)
      atTop (𝓝 ((mertensGenConst b) ^ (-b))) := by
  have h_inv := (tendsto_mertensGenProd_mul_rpow_log hb).inv₀
    (Real.rpow_pos_of_pos (mertensGenConst_pos b) b).ne'
  rw [← Real.rpow_neg (mertensGenConst_pos b).le] at h_inv
  exact h_inv.congr fun x ↦ by rw [mul_inv, div_eq_mul_inv]

private lemma exists_abs_sub_le_div_log_of_log_bound {f : ℝ → ℝ} {L B K : ℝ}
    (hL_pos : 0 < L) (hB : Real.exp 1 ≤ B) (hK_pos : 0 < K)
    (hf_pos : ∀ x : ℝ, 2 ≤ x → 0 < f x)
    (hf_bdd : ∃ M > 0, ∀ x : ℝ, 2 ≤ x → x ≤ max B (Real.exp K) → f x ≤ M)
    (hlog : ∀ x : ℝ, B < x → |Real.log (f x) - Real.log L| ≤ K / Real.log x) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |f x - L| ≤ C / Real.log x := by
  obtain ⟨M, hM_pos, hM⟩ := hf_bdd
  set X₀ : ℝ := max B (Real.exp K) + 1
  have h2e : (2 : ℝ) < Real.exp 1 := two_lt_exp_one
  have hX₀_gt_B : B < X₀ := (le_max_left B (Real.exp K)).trans_lt (lt_add_one _)
  have hlogX₀_pos : 0 < Real.log X₀ := Real.log_pos (by linarith)
  refine ⟨max (2 * L * K) ((M + L) * Real.log X₀), by positivity, fun x hx2 ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt x (max B (Real.exp K)) with hx_small | hx_large
  · have hfx_le : f x ≤ M := hM x hx2 hx_small
    have hfx_pos : 0 < f x := hf_pos x hx2
    have habs : |f x - L| ≤ M + L := by
      rw [abs_le]; constructor <;> linarith
    have hlog_le : Real.log x ≤ Real.log X₀ :=
      Real.log_le_log (by linarith) (hx_small.trans (lt_add_one _).le)
    have hlogx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
    calc |f x - L| ≤ M + L := habs
      _ = ((M + L) * Real.log x) / Real.log x := by field_simp
      _ ≤ ((M + L) * Real.log X₀) / Real.log x :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_le (by positivity)) hlogx_pos.le
      _ ≤ max (2 * L * K) ((M + L) * Real.log X₀) / Real.log x :=
          div_le_div_of_nonneg_right (le_max_right _ _) hlogx_pos.le
  · have hx_gt_B : B < x := (le_max_left B (Real.exp K)).trans_lt hx_large
    have hx_gt_expK : Real.exp K < x := (le_max_right B (Real.exp K)).trans_lt hx_large
    have hK_lt_log : K < Real.log x := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos K) hx_gt_expK
    have h_diff := hlog x hx_gt_B
    have h_le_one : |Real.log (f x) - Real.log L| ≤ 1 :=
      h_diff.trans ((div_le_one hlogx_pos).mpr hK_lt_log.le)
    have hfx_eq : f x - L = L * (Real.exp (Real.log (f x) - Real.log L) - 1) := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      rw [Real.exp_sub, Real.exp_log (hf_pos x hx2), Real.exp_log hL_pos]
      field_simp
    rw [hfx_eq, abs_mul, abs_of_pos hL_pos]
    have hexp_bound := Real.abs_exp_sub_one_le h_le_one
    calc L * |Real.exp (Real.log (f x) - Real.log L) - 1|
        ≤ L * (2 * |Real.log (f x) - Real.log L|) :=
          mul_le_mul_of_nonneg_left hexp_bound hL_pos.le
      _ ≤ L * (2 * (K / Real.log x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_diff zero_le_two) hL_pos.le
      _ = (2 * L * K) / Real.log x := by ring
      _ ≤ max (2 * L * K) ((M + L) * Real.log X₀) / Real.log x :=
          div_le_div_of_nonneg_right (le_max_left _ _) hlogx_pos.le

/-- **Quantitative generalized Mertens third theorem**: for every real parameter $b > 0$, there
exists $C > 0$ such that for all $x \ge 2$,
`|mertensGenProd b x * (log x) ^ b - (mertensGenConst b) ^ b| ≤ C / log x`. -/
theorem exists_abs_mertensGenProd_mul_rpow_log_sub_le {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |mertensGenProd b x * (Real.log x) ^ b - (mertensGenConst b) ^ b| ≤
        C / Real.log x := by
  have hK_pos : 0 < 15 * b + 8 * b ^ 2 * Real.log 4 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine exists_abs_sub_le_div_log_of_log_bound
    (Real.rpow_pos_of_pos (mertensGenConst_pos b) b)
    (le_max_left (Real.exp 1) (2 * b)) hK_pos
    (fun x hx2 ↦ mul_pos (mertensGenProd_pos b x)
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) b))
    ?_
    (fun x hx ↦ abs_log_mertensGenProd_mul_rpow_sub_le hb hx)
  set U := max (max (Real.exp 1) (2 * b)) (Real.exp (15 * b + 8 * b ^ 2 * Real.log 4))
  have hU_ge_2 : 2 ≤ U := two_lt_exp_one.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by linarith)
  refine ⟨(Real.log U) ^ b, Real.rpow_pos_of_pos hlogU_pos b, fun x hx2 hxU ↦ ?_⟩
  have hprod_le_one : mertensGenProd b x ≤ 1 := by
    rw [mertensGenProd_apply]
    refine prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
      have hu : b / (p : ℝ) < 1 := (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hbp
      linarith
    · have : 0 ≤ b / (p : ℝ) := div_nonneg hb.le (Nat.cast_nonneg p)
      linarith
  have hlog_mono : (Real.log x) ^ b ≤ (Real.log U) ^ b :=
    Real.rpow_le_rpow (Real.log_pos (by linarith)).le (Real.log_le_log (by linarith) hxU) hb.le
  calc mertensGenProd b x * (Real.log x) ^ b
      ≤ 1 * (Real.log U) ^ b :=
        mul_le_mul hprod_le_one hlog_mono
          (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) b).le zero_le_one
    _ = (Real.log U) ^ b := one_mul _

/-- **Quantitative reciprocal generalized Mertens third theorem**: for every real parameter $b > 0$,
there exists $C > 0$ such that for all $x \ge 2$,
`|(mertensGenProd b x)⁻¹ / (log x) ^ b - (mertensGenConst b) ^ (-b)| ≤ C / log x`. -/
theorem exists_abs_inv_mertensGenProd_div_rpow_log_sub_le {b : ℝ} (hb : 0 < b) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(mertensGenProd b x)⁻¹ / (Real.log x) ^ b - (mertensGenConst b) ^ (-b)| ≤
        C / Real.log x := by
  have hK_pos : 0 < 15 * b + 8 * b ^ 2 * Real.log 4 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine exists_abs_sub_le_div_log_of_log_bound
    (Real.rpow_pos_of_pos (mertensGenConst_pos b) (-b))
    (le_max_left (Real.exp 1) (2 * b)) hK_pos
    (fun x hx2 ↦ div_pos (inv_pos.mpr (mertensGenProd_pos b x))
      (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) b))
    ?_
    (fun x hx ↦ ?_)
  · set U := max (max (Real.exp 1) (2 * b)) (Real.exp (15 * b + 8 * b ^ 2 * Real.log 4))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let P_U : ℝ := ∏ p ∈ (Icc 1 ⌊U⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ b < (p : ℝ)),
      ((p : ℝ) / ((p : ℝ) - b))
    have hP_U_pos : 0 < P_U := by
      refine prod_pos fun p hp ↦ ?_
      rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
      exact div_pos (Nat.cast_pos.mpr hp_prime.pos) (sub_pos.mpr hbp)
    refine ⟨P_U / (Real.log 2) ^ b,
      div_pos hP_U_pos (Real.rpow_pos_of_pos hlog2_pos b), fun x hx2 hxU ↦ ?_⟩
    have h_inv_le : (mertensGenProd b x)⁻¹ ≤ P_U := by
      rw [inv_mertensGenProd_eq_prod_div_sub]
      refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun p hp ↦ ?_) (fun p hp _ ↦ ?_)
      · intro p hp
        simp only [mem_filter, mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hxU)⟩, hp.2⟩
      · rcases (mem_filter.mp hp).2 with ⟨hp_prime, hbp⟩
        exact (div_pos (Nat.cast_pos.mpr hp_prime.pos) (sub_pos.mpr hbp)).le
      · rcases (mem_filter.mp hp).2 with ⟨_, hbp⟩
        exact (one_le_div (sub_pos.mpr hbp)).mpr (by linarith)
    have h_rpow_ge : (Real.log 2) ^ b ≤ (Real.log x) ^ b :=
      Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log zero_lt_two hx2) hb.le
    exact div_le_div₀ hP_U_pos.le h_inv_le (Real.rpow_pos_of_pos hlog2_pos b) h_rpow_ge
  · have h_eq1 : (mertensGenProd b x)⁻¹ / (Real.log x) ^ b =
        (mertensGenProd b x * (Real.log x) ^ b)⁻¹ := by
      rw [mul_inv, div_eq_mul_inv]
    have h_eq2 : (mertensGenConst b) ^ (-b) = ((mertensGenConst b) ^ b)⁻¹ :=
      Real.rpow_neg (mertensGenConst_pos b).le b
    rw [h_eq1, h_eq2, Real.log_inv (mertensGenProd b x * (Real.log x) ^ b),
      Real.log_inv ((mertensGenConst b) ^ b)]
    have heq : -Real.log (mertensGenProd b x * (Real.log x) ^ b) -
        -Real.log ((mertensGenConst b) ^ b) =
        -(Real.log (mertensGenProd b x * (Real.log x) ^ b) -
          Real.log ((mertensGenConst b) ^ b)) := by ring
    rw [heq, abs_neg]
    exact abs_log_mertensGenProd_mul_rpow_sub_le hb hx

/-- **Classical Mertens third theorem ($b = 1$, limit form)**:
`(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / p)) * log x` converges to `exp (-γ)` as
$x \to \infty$. -/
theorem tendsto_prod_prime_one_sub_one_div_mul_log :
    Tendsto (fun x : ℝ ↦
        (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log x)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := tendsto_mertensGenProd_mul_rpow_log zero_lt_one
  rw [Real.rpow_one, mertensGenConst_one] at h
  exact h.congr fun x ↦ by rw [mertensGenProd_one_eq_prod_prime, Real.rpow_one]

/-- **Classical reciprocal Mertens third theorem ($b = 1$, limit form)**:
`(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, p / (p - 1)) / log x` converges to `exp γ` as
$x \to \infty$. -/
theorem tendsto_prod_prime_div_sub_one_div_log :
    Tendsto (fun x : ℝ ↦
        (∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  have h := tendsto_inv_mertensGenProd_div_rpow_log zero_lt_one
  rw [Real.rpow_neg_one, inv_mertensGenConst_one] at h
  exact h.congr fun x ↦ by rw [inv_mertensGenProd_one_eq_prod_prime_div_sub_one, Real.rpow_one]

/-- **Quantitative classical Mertens third theorem ($b = 1$)**: there exists $C > 0$ such that for
all $x \ge 2$,
`|(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / p)) * log x - exp (-γ)| ≤ C / log x`. -/
theorem exists_abs_prod_prime_one_sub_one_div_mul_log_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) * Real.log x -
          Real.exp (-Real.eulerMascheroniConstant)| ≤ C / Real.log x := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_mertensGenProd_mul_rpow_log_sub_le zero_lt_one
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have h := hC x hx
  rwa [mertensGenProd_one_eq_prod_prime, Real.rpow_one, Real.rpow_one, mertensGenConst_one] at h

/-- **Quantitative classical reciprocal Mertens third theorem ($b = 1$)**: there exists $C > 0$ such
that for all $x \ge 2$,
`|(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, p / (p - 1)) / log x - exp γ| ≤ C / log x`. -/
theorem exists_abs_prod_prime_div_sub_one_div_log_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∏ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1))) / Real.log x -
          Real.exp Real.eulerMascheroniConstant| ≤ C / Real.log x := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_inv_mertensGenProd_div_rpow_log_sub_le zero_lt_one
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have h := hC x hx
  rwa [inv_mertensGenProd_one_eq_prod_prime_div_sub_one, Real.rpow_one, Real.rpow_neg_one,
    inv_mertensGenConst_one] at h

end GeneralizedMertensThird

end EulerProduct
