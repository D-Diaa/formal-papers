module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

import Mathlib.Data.Finset.NatDivisors

/-!
# Squarefree Exponential Sums and Möbius-Square Hyperbola Decomposition

This module defines the exponential sum over squarefree integers `CircleMethod.sqfreeExpSum` and
establishes its basic analytical and arithmetic properties:

- **Definition and analytic API**: `CircleMethod.sqfreeExpSum`, definitional equation
  `CircleMethod.sqfreeExpSum_def`, vanishing below $1$ (`CircleMethod.sqfreeExpSum_of_lt_one`),
  zero-frequency evaluation (`CircleMethod.sqfreeExpSum_zero_freq`), $1$-periodicity
  (`CircleMethod.sqfreeExpSum_periodic`), continuity (`CircleMethod.continuous_sqfreeExpSum`),
  and the trivial bound `CircleMethod.norm_sqfreeExpSum_le`.
- **Möbius-square sieve identity and hyperbola decomposition**:
  `CircleMethod.moebius_sq_eq_sum_sq_dvd` expresses $\mu(n)^2 = \sum_{d^2 \mid n} \mu(d)$ via
  multiplicativity on prime powers, and `CircleMethod.sqfreeExpSum_eq_sum_sqrt` rewrites
  $S_{\mu^2}(X; \theta)$ as a double sum over $1 \le d \le \sqrt{X}$ and $1 \le m \le X / d^2$.

## Main declarations

- `CircleMethod.sqfreeExpSum`: exponential sum $\sum_{1 \le n \le N} \mu(n)^2 e(n\alpha)$.
- `CircleMethod.sqfreeExpSum_def`, `CircleMethod.sqfreeExpSum_of_lt_one`,
  `CircleMethod.sqfreeExpSum_zero_freq`, `CircleMethod.sqfreeExpSum_periodic`,
  `CircleMethod.continuous_sqfreeExpSum`, `CircleMethod.norm_sqfreeExpSum_le`.
- `CircleMethod.moebius_sq_eq_sum_sq_dvd`, `CircleMethod.sqfreeExpSum_eq_sum_sqrt`.
-/

public section

namespace CircleMethod

/-! ### Squarefree exponential sum and basic API -/

/-- Exponential sum $\sum_{1 \le n \le N} \mu(n)^2\, e(n\alpha)$ over squarefree integers. -/
noncomputable def sqfreeExpSum (N α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * α)

/-- Definitional equality for `CircleMethod.sqfreeExpSum`. -/
theorem sqfreeExpSum_def (N α : ℝ) :
    sqfreeExpSum N α =
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * α) := by
  rfl

/-- When $N < 1$, the summation range of `CircleMethod.sqfreeExpSum N α` is empty and vanishes. -/
@[simp, grind =]
theorem sqfreeExpSum_of_lt_one {N : ℝ} (hN : N < 1) (α : ℝ) : sqfreeExpSum N α = 0 := by
  rw [sqfreeExpSum_def, Nat.floor_eq_zero.mpr hN]
  simp

/-- At frequency $\alpha = 0$, `CircleMethod.sqfreeExpSum N 0` reduces to the sum of $\mu(n)^2$. -/
@[simp, grind =]
theorem sqfreeExpSum_zero_freq (N : ℝ) :
    sqfreeExpSum N 0 = ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, (ArithmeticFunction.moebius n : ℂ) ^ 2 := by
  simp [sqfreeExpSum_def]

/-- The squarefree exponential sum `CircleMethod.sqfreeExpSum N` is $1$-periodic in $\alpha$. -/
theorem sqfreeExpSum_periodic (N : ℝ) : Function.Periodic (sqfreeExpSum N) 1 := by
  intro α
  simp only [sqfreeExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (α + 1) = n * α + (n : ℤ) by push_cast; ring, stdExp_add_intCast]

/-- Continuity of `CircleMethod.sqfreeExpSum N` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_sqfreeExpSum (N : ℝ) : Continuous (sqfreeExpSum N) := by
  rw [show sqfreeExpSum N = fun α ↦
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * α)
    from funext (sqfreeExpSum_def N)]
  fun_prop

/-- Trivial upper bound $\left\|S_{\mu^2}(N; \alpha)\right\| \le N$ for every $N \ge 0$. -/
theorem norm_sqfreeExpSum_le {N : ℝ} (hN : 0 ≤ N) (α : ℝ) :
    ‖sqfreeExpSum N α‖ ≤ N := by
  rw [sqfreeExpSum_def]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊N⌋₊,
          ‖((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊N⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul, norm_stdExp, mul_one, norm_pow, Complex.norm_intCast]
        have habs : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        nlinarith [abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
    _ = (⌊N⌋₊ : ℝ) := by simp
    _ ≤ N := Nat.floor_le hN

/-! ### Möbius-square sieve identity and hyperbola decomposition -/

private lemma sum_divisors_sq_dvd_moebius_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a.Coprime b) :
    ∑ d ∈ (a * b).divisors.filter (fun d ↦ d ^ 2 ∣ a * b), ArithmeticFunction.moebius d =
      (∑ d ∈ a.divisors.filter (fun d ↦ d ^ 2 ∣ a), ArithmeticFunction.moebius d) *
        (∑ d ∈ b.divisors.filter (fun d ↦ d ^ 2 ∣ b), ArithmeticFunction.moebius d) := by
  open scoped Pointwise in
  set Sa := a.divisors.filter (fun d ↦ d ^ 2 ∣ a)
  set Sb := b.divisors.filter (fun d ↦ d ^ 2 ∣ b)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨mul_dvd_mul hp.1.1.1 hp.2.1.1, by positivity⟩, ?_⟩
    rw [mul_pow]
    exact mul_dvd_mul hp.1.2 hp.2.2
  · intro p₁ hp₁ p₂ hp₂ h
    refine hab.mul_injOn_divisors ?_ ?_ h
    · rw [Finset.mem_coe, Finset.mem_product] at hp₁ ⊢
      exact ⟨Finset.filter_subset _ _ hp₁.1, Finset.filter_subset _ _ hp₁.2⟩
    · rw [Finset.mem_coe, Finset.mem_product] at hp₂ ⊢
      exact ⟨Finset.filter_subset _ _ hp₂.1, Finset.filter_subset _ _ hp₂.2⟩
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
    have hmul : d ∈ a.divisors * b.divisors := by
      rw [← Nat.divisors_mul, Nat.mem_divisors]
      exact hd.1
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_mul.mp hmul
    refine ⟨(d₁, d₂), ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hd₁_dvd : d₁ ∣ a := Nat.dvd_of_mem_divisors hd₁
    have hd₂_dvd : d₂ ∣ b := Nat.dvd_of_mem_divisors hd₂
    have hcop₁ : (d₁ ^ 2).Coprime b := (hab.coprime_dvd_left hd₁_dvd).pow_left 2
    have hcop₂ : a.Coprime (d₂ ^ 2) := (hab.coprime_dvd_right hd₂_dvd).pow_right 2
    have hsq : d₁ ^ 2 * d₂ ^ 2 ∣ a * b := by simpa [mul_pow] using hd.2
    refine ⟨⟨hd₁, hcop₁.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hsq)⟩,
      ⟨hd₂, hcop₂.symm.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hsq)⟩⟩
  · rintro ⟨d₁, d₂⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
      Nat.mem_divisors, Nat.mem_divisors] at hp
    exact (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((hab.coprime_dvd_left hp.1.1.1).coprime_dvd_right hp.2.1.1)).symm

/-- Sieve identity for the indicator of squarefree integers: for every $n \ge 1$,
$\mu(n)^2 = \sum_{d^2 \mid n} \mu(d)$. -/
theorem moebius_sq_eq_sum_sq_dvd {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.moebius n) ^ 2 =
      ∑ d ∈ n.divisors.filter (fun d ↦ d ^ 2 ∣ n), ArithmeticFunction.moebius d := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [Finset.sum_filter]
  | prime_pow p k hp hk =>
    rw [ArithmeticFunction.moebius_apply_prime_pow hp hk.ne', Finset.sum_filter,
      Nat.sum_divisors_prime_pow hp]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk2
    · norm_num [Finset.sum_range_succ, ArithmeticFunction.moebius_apply_one]
      intro hdvd
      have hle := Nat.le_of_dvd hp.pos hdvd
      nlinarith [hp.two_le]
    · have hzero : (if k = 1 then (-1 : ℤ) else 0) ^ 2 = 0 := by simp [hk2.ne']
      rw [hzero]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hk2 : 2 ≤ k)
      rw [show 2 + m + 1 = (m + 1) + 1 + 1 by omega]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, one_pow, one_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
        zero_add, pow_one]
      have hp2_dvd : p ^ 2 ∣ p ^ (2 + m) := Nat.pow_dvd_pow p (by omega)
      have htail : ∑ x ∈ Finset.range (m + 1),
          (if (p ^ (x + 1 + 1)) ^ 2 ∣ p ^ (2 + m) then
            ArithmeticFunction.moebius (p ^ (x + 1 + 1))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs
        · exact ArithmeticFunction.moebius_apply_prime_pow hp (by omega) |>.trans (by simp)
        · rfl
      simp only [hp2_dvd, ↓reduceIte, ArithmeticFunction.moebius_apply_prime hp, htail]
      ring
  | coprime a b ha hb hab iha ihb =>
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, mul_pow,
      iha ha.le, ihb hb.le, sum_divisors_sq_dvd_moebius_mul ha.le hb.le hab]

/-- Hyperbola decomposition of the squarefree exponential sum: for $X \ge 0$,
$S_{\mu^2}(X; \theta) = \sum_{1 \le d \le \sqrt{X}} \mu(d) \sum_{1 \le m \le X / d^2}
e(d^2 m \theta)$. -/
theorem sqfreeExpSum_eq_sum_sqrt {X : ℝ} (hX : 0 ≤ X) (θ : ℝ) :
    sqfreeExpSum X θ =
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (ArithmeticFunction.moebius d : ℂ) *
        ∑ m ∈ Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊, stdExp (((d : ℝ) ^ 2 * m) * θ) := by
  rw [sqfreeExpSum_def]
  have h1 : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
      ((ArithmeticFunction.moebius n : ℂ) ^ 2) * stdExp (n * θ) =
        ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊,
          if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℂ) * stdExp (n * θ) else 0 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hmu : ((ArithmeticFunction.moebius n : ℂ) ^ 2) =
        ∑ d ∈ n.divisors.filter (fun d ↦ d ^ 2 ∣ n), (ArithmeticFunction.moebius d : ℂ) := by
      exact_mod_cast moebius_sq_eq_sum_sq_dvd hn.1
    rw [hmu, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdn, _⟩, hd2⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn.1
      have hd2_le : (d : ℝ) ^ 2 ≤ X := by
        have hnat : d ^ 2 ≤ ⌊X⌋₊ := (Nat.le_of_dvd hn.1 hd2).trans hn.2
        exact (by exact_mod_cast hnat : (d : ℝ) ^ 2 ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)
      have hds : (d : ℝ) ≤ Real.sqrt X := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg d)]
        exact Real.sqrt_le_sqrt hd2_le
      exact ⟨⟨hd1, Nat.le_floor hds⟩, hd2⟩
    · rintro ⟨⟨hd1, _⟩, hd2⟩
      exact ⟨⟨dvd_trans (dvd_pow_self d (by norm_num)) hd2, by omega⟩, hd2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd.1
  have hd_ne : d ≠ 0 := by omega
  have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (fun n ↦ d ^ 2 ∣ n) =
      (Finset.Icc 1 ⌊X / (d : ℝ) ^ 2⌋₊).image (fun m ↦ d ^ 2 * m) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnX⟩, ⟨m, rfl⟩⟩
      have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hn1
        · omega
      have hmul : (d : ℝ) ^ 2 * (m : ℝ) ≤ X := by
        have hle : ((d ^ 2 * m : ℕ) : ℝ) ≤ X :=
          (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX)
        push_cast at hle
        exact hle
      exact ⟨m, ⟨hm1, Nat.le_floor ((le_div_iff₀' (sq_pos_of_pos hd_pos)).mpr hmul)⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hmX⟩, rfl⟩
      have hm_le : (m : ℝ) ≤ X / (d : ℝ) ^ 2 :=
        (Nat.cast_le.mpr hmX).trans (Nat.floor_le (div_nonneg hX (sq_nonneg (d : ℝ))))
      have hmul : ((d ^ 2 * m : ℕ) : ℝ) ≤ X := by
        push_cast
        exact (le_div_iff₀' (sq_pos_of_pos hd_pos)).mp hm_le
      exact ⟨⟨Nat.mul_pos (pow_pos hd.1 2) hm1, Nat.le_floor hmul⟩, dvd_mul_right _ _⟩
  rw [← Finset.sum_filter, hfilt,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ (pow_ne_zero 2 hd_ne) h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  ring_nf

end CircleMethod
