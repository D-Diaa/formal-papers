module

public import PaperLib.NumberTheory.DiophantineApproximation.CatalanConstant.LinearForms

/-!
# Denominator Bounds for Rivoal–Zudilin–Nesterenko Linear Forms

This module establishes the sharp denominator bounds for the rational coefficients $u_n$
(`PaperLib.Rat.nesterenkoCoeff`) and $v_n$ (`PaperLib.Rat.nesterenkoConstTerm`) in the
Rivoal–Zudilin–Nesterenko linear forms $J_n = u_n G - v_n$ for Catalan's constant:

1. **Factorial-binomial divisibility and $u_n$ denominators**:
   `PaperLib.Rat.nat_factorial_mul_dvd_two_mul_factorial` proves
   $a! \, (2b)! \, (a - b)! \mid (2a)! \, b!$ for $b \le a$ via Legendre's formula and
   quotient-remainder division, yielding integrality (`den = 1`) of $4^n c_{n,\ell}$
   (`PaperLib.Rat.den_four_pow_mul_nesterenkoLagrange`) and $4^{2n} u_n$
   (`PaperLib.Rat.den_four_pow_two_mul_nesterenkoCoeff`).
2. **Closed forms and `Nat.lcmUpto` divisibility for $r_{n,\ell}$**:
   Explicit closed forms `PaperLib.Rat.nesterenkoR_zero_left_eq` ($r_{0,\ell}$ for $\ell \ge 1$)
   and `PaperLib.Rat.nesterenkoR_zero_right_eq` ($r_{n,0}$), divisibility by `Nat.lcmUpto` via
   `Chebyshev.mul_choose_dvd_lcmUpto`, and two-dimensional recurrence induction
   `PaperLib.Rat.den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR` showing that
   $4^i L_{2N}^2 r_{i,j} \in \mathbb{Z}$ for all $i, j \le N$.
3. **Main denominator theorem for $v_n$**:
   `PaperLib.Rat.den_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm` shows
   $4^{2n} L_{2n}^2 v_n \in \mathbb{Z}$, together with integer-witness corollaries
   `PaperLib.Rat.exists_int_four_pow_two_mul_nesterenkoCoeff` and
   `PaperLib.Rat.exists_int_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm`.

## Main declarations

* `PaperLib.Rat.nat_factorial_mul_dvd_two_mul_factorial`
* `PaperLib.Rat.den_four_pow_mul_nesterenkoLagrange`
* `PaperLib.Rat.den_four_pow_two_mul_nesterenkoCoeff`
* `PaperLib.Rat.nesterenkoR_zero_left_eq`,
  `PaperLib.Rat.den_lcmUpto_sq_mul_nesterenkoR_zero`
* `PaperLib.Rat.nesterenkoR_zero_right_eq`,
  `PaperLib.Rat.den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR_zero`
* `PaperLib.Rat.den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR`
* `PaperLib.Rat.den_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm`
* `PaperLib.Rat.exists_int_four_pow_two_mul_nesterenkoCoeff`
* `PaperLib.Rat.exists_int_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm`

## References

* T. Rivoal and W. Zudilin, *Diophantine properties of numbers related to Catalan's constant*,
  Math. Ann. 326 (2003), 705–721, `doi:10.1007/s00208-003-0420-2`.
* Yu. V. Nesterenko, *On Catalan's constant*, Proc. Steklov Inst. Math. 292 (2016), 153–170,
  `doi:10.1134/s0081543816010107`.
* T. M. Apostol, *Introduction to Analytic Number Theory*, Springer, 1976,
  `doi:10.1007/978-3-662-28579-4`.
-/

public section

open scoped Nat

namespace PaperLib

namespace Rat

section Helpers

private lemma den_mul_eq_one {a b : ℚ} (ha : a.den = 1) (hb : b.den = 1) :
    (a * b).den = 1 := by
  rw [← Rat.intCast_num_of_den_eq_one ha, ← Rat.intCast_num_of_den_eq_one hb, ← Int.cast_mul,
    Rat.den_intCast]

private lemma den_add_eq_one {a b : ℚ} (ha : a.den = 1) (hb : b.den = 1) :
    (a + b).den = 1 := by
  rw [← Rat.intCast_num_of_den_eq_one ha, ← Rat.intCast_num_of_den_eq_one hb, ← Int.cast_add,
    Rat.den_intCast]

private lemma den_sub_eq_one {a b : ℚ} (ha : a.den = 1) (hb : b.den = 1) :
    (a - b).den = 1 := by
  rw [← Rat.intCast_num_of_den_eq_one ha, ← Rat.intCast_num_of_den_eq_one hb, ← Int.cast_sub,
    Rat.den_intCast]

private lemma den_pow_eq_one {a : ℚ} (ha : a.den = 1) (k : ℕ) : (a ^ k).den = 1 := by
  rw [← Rat.intCast_num_of_den_eq_one ha, ← Int.cast_pow, Rat.den_intCast]

private lemma den_sum_eq_one {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ x ∈ s, (f x).den = 1) : (∑ x ∈ s, f x).den = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha]
    exact den_add_eq_one (hf _ (Finset.mem_insert_self _ _))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma den_natCast_div_eq_one {m d : ℕ} (hdvd : d ∣ m) :
    ((m : ℚ) / (d : ℚ)).den = 1 := by
  rw [← Rat.natCast_div m d hdvd, Rat.den_natCast]

private lemma div_add_two_mul_div_add_sub_div_le {a b d : ℕ} (hd : 0 < d) (hba : b ≤ a) :
    a / d + (2 * b) / d + (a - b) / d ≤ (2 * a) / d + b / d := by
  have ha : a = b + (a - b) := (Nat.add_sub_of_le hba).symm
  have h1 : a / d = b / d + (a - b) / d + if d ≤ b % d + (a - b) % d then 1 else 0 := by
    conv_lhs => rw [ha]
    exact Nat.add_div hd
  have h2b : (2 * b) / d = b / d + b / d + if d ≤ b % d + b % d then 1 else 0 := by
    rw [Nat.two_mul]
    exact Nat.add_div hd
  have h2a : (2 * a) / d = a / d + a / d + if d ≤ a % d + a % d then 1 else 0 := by
    rw [Nat.two_mul]
    exact Nat.add_div hd
  have hmod : a % d = (b % d + (a - b) % d) % d := by
    conv_lhs => rw [ha]
    exact Nat.add_mod b (a - b) d
  by_cases hcarry : d ≤ b % d + (a - b) % d
  · split_ifs at h1 h2b h2a <;> omega
  · have hlt : b % d + (a - b) % d < d := Nat.lt_of_not_ge hcarry
    rw [Nat.mod_eq_of_lt hlt] at hmod
    split_ifs at h1 h2b h2a <;> omega

end Helpers

section BinomialDivisibility

/-- For any `b ≤ a`, the product `a ! * (2 * b)! * (a - b)!` divides `(2 * a)! * b !`. -/
theorem nat_factorial_mul_dvd_two_mul_factorial {a b : ℕ} (hba : b ≤ a) :
    a ! * (2 * b)! * (a - b)! ∣ (2 * a)! * b ! := by
  have hlhs_ne : a ! * (2 * b)! * (a - b)! ≠ 0 := by positivity
  have hrhs_ne : (2 * a)! * b ! ≠ 0 := by positivity
  rw [← Nat.factorization_prime_le_iff_dvd hlhs_ne hrhs_ne]
  intro p hp
  have hf : ∀ x : ℕ, x ≤ 2 * a →
      (x !).factorization p = ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * a) + 1), x / p ^ i :=
    fun x hx ↦ Nat.factorization_factorial hp
      (Nat.lt_succ_of_le (Nat.log_mono_right hx))
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero b)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [hf a (by omega), hf (2 * b) (by omega), hf (a - b) (by omega), hf (2 * a) le_rfl,
    hf b (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact div_add_two_mul_div_add_sub_div_le (pow_pos hp.pos i) hba

/-- For every `n, l : ℕ`, `(4 : ℚ) ^ n * nesterenkoLagrange n l` is an integer (`den = 1`). -/
theorem den_four_pow_mul_nesterenkoLagrange (n l : ℕ) :
    ((4 : ℚ) ^ n * nesterenkoLagrange n l).den = 1 := by
  by_cases hln : l ≤ n
  · rw [nesterenkoLagrange_def]
    have h4 : (4 : ℚ) ^ n ≠ 0 := by positivity
    have hpow : (4 : ℚ) ^ n * ((-1 : ℚ) ^ (n + l) * (n.choose l : ℚ) * ((4 : ℚ) ^ n)⁻¹ *
        (((2 * n + 2 * l)! * l ! : ℚ) / ((n + l)! * (2 * l)! * n ! : ℚ))) =
        (-1 : ℚ) ^ (n + l) * (n.choose l : ℚ) *
          (((2 * n + 2 * l)! * l ! : ℚ) / ((n + l)! * (2 * l)! * n ! : ℚ)) := by
      field_simp [h4]
    rw [hpow]
    have hdvd : (n + l)! * (2 * l)! * n ! ∣ (2 * n + 2 * l)! * l ! := by
      have h := nat_factorial_mul_dvd_two_mul_factorial (a := n + l) (b := l) (by omega)
      simpa [Nat.add_sub_cancel, show 2 * (n + l) = 2 * n + 2 * l by omega] using h
    refine den_mul_eq_one (den_mul_eq_one (den_pow_eq_one (by norm_num) (n + l))
      (Rat.den_natCast _)) ?_
    simpa only [Nat.cast_mul] using den_natCast_div_eq_one hdvd
  · rw [nesterenkoLagrange_eq_zero_of_lt (Nat.lt_of_not_ge hln), mul_zero, Rat.den_zero]

/-- For every `n : ℕ`, `(4 : ℚ) ^ (2 * n) * nesterenkoCoeff n` is an integer (`den = 1`). -/
theorem den_four_pow_two_mul_nesterenkoCoeff (n : ℕ) :
    ((4 : ℚ) ^ (2 * n) * nesterenkoCoeff n).den = 1 := by
  rw [nesterenkoCoeff_def]
  have h4 : (4 : ℚ) ^ (2 * n) ≠ 0 := by positivity
  have heq : (4 : ℚ) ^ (2 * n) * (8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n))⁻¹ *
      ∑ j ∈ Finset.range (n + 1), (4 : ℚ) ^ j * (n.choose j : ℚ) *
        (((2 * n + 2 * j)! * j ! : ℚ) / (((n + j)! * (2 * j)! * n ! : ℚ))) *
        (((2 * n)! * j ! : ℚ) / ((n ! * (2 * j)! * (n - j)! : ℚ)))) =
      8 * (-1 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (4 : ℚ) ^ j * (n.choose j : ℚ) *
        (((2 * n + 2 * j)! * j ! : ℚ) / (((n + j)! * (2 * j)! * n ! : ℚ))) *
        (((2 * n)! * j ! : ℚ) / ((n ! * (2 * j)! * (n - j)! : ℚ))) := by
    calc _ = 8 * (-1 : ℚ) ^ n * ((4 : ℚ) ^ (2 * n) * ((4 : ℚ) ^ (2 * n))⁻¹) *
            ∑ j ∈ Finset.range (n + 1), (4 : ℚ) ^ j * (n.choose j : ℚ) *
              (((2 * n + 2 * j)! * j ! : ℚ) / (((n + j)! * (2 * j)! * n ! : ℚ))) *
              (((2 * n)! * j ! : ℚ) / ((n ! * (2 * j)! * (n - j)! : ℚ))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h4, mul_one]
  rw [heq]
  refine den_mul_eq_one (den_mul_eq_one (by norm_num) (den_pow_eq_one (by norm_num) n)) ?_
  refine den_sum_eq_one fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdvd1 : (n + j)! * (2 * j)! * n ! ∣ (2 * n + 2 * j)! * j ! := by
    have h := nat_factorial_mul_dvd_two_mul_factorial (a := n + j) (b := j) (by omega)
    simpa [Nat.add_sub_cancel, show 2 * (n + j) = 2 * n + 2 * j by omega] using h
  have hdvd2 : n ! * (2 * j)! * (n - j)! ∣ (2 * n)! * j ! :=
    nat_factorial_mul_dvd_two_mul_factorial hjn
  refine den_mul_eq_one (den_mul_eq_one (den_mul_eq_one (den_pow_eq_one (by norm_num) j)
    (Rat.den_natCast _)) ?_) ?_
  · simpa only [Nat.cast_mul] using den_natCast_div_eq_one hdvd1
  · simpa only [Nat.cast_mul] using den_natCast_div_eq_one hdvd2

end BinomialDivisibility

section NesterenkoRClosedForms

private lemma two_mul_add_two_choose_add_one (m : ℕ) :
    (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * m + 1) m
  rw [← Nat.choose_symm_half m, show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h
  have h2 : (m + 1) * (2 * m + 2).choose (m + 1) =
      (m + 1) * (2 * (2 * m + 1).choose (m + 1)) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) h2

private lemma add_two_mul_choose_two_mul_add_three (m : ℕ) :
    (m + 2) * (2 * m + 3).choose (m + 2) = 2 * (2 * m + 3) * (2 * m + 1).choose (m + 1) := by
  have h := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
  rw [two_mul_add_two_choose_add_one m] at h
  linarith

private lemma add_one_mul_two_mul_add_two_choose (m : ℕ) :
    (m + 1) * (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h := Nat.add_one_mul_choose_eq (2 * m) m
  rw [two_mul_add_two_choose_add_one m]
  linarith

/-- Closed-form formula for `PaperLib.Rat.nesterenkoR 0 l` when `1 ≤ l`:
$r_{0,\ell} = -4 \sum_{k=1}^{\ell}
\frac{4^{\ell-k} \binom{2k-2}{k-1}}{(2k-1) \ell \binom{2\ell-1}{\ell}}$. -/
theorem nesterenkoR_zero_left_eq {l : ℕ} (hl : 1 ≤ l) :
    nesterenkoR 0 l =
      -4 * ∑ k ∈ Finset.Icc 1 l,
        (4 : ℚ) ^ (l - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
          ((2 * (k : ℚ) - 1) * ((l : ℚ) * ((2 * l - 1).choose l : ℚ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  induction m with
  | zero =>
    norm_num [nesterenkoR_zero_one]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [show m + 1 + 1 = m + 2 by omega, nesterenkoR_zero_add_two, ih hm1,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), mul_add (-4 : ℚ)]
    have hc1 : (2 * (m + 1) - 1 : ℕ) = 2 * m + 1 := by omega
    have hc2 : (2 * (m + 2) - 1 : ℕ) = 2 * m + 3 := by omega
    have hc3 : (2 * (m + 2) - 2 : ℕ) = 2 * m + 2 := by omega
    have hD_rel : (((m + 2 : ℕ) : ℚ) * ((2 * m + 3).choose (m + 2) : ℚ)) =
        2 * (2 * (m : ℚ) + 3) * ((2 * m + 1).choose (m + 1) : ℚ) := by
      exact_mod_cast add_two_mul_choose_two_mul_add_three m
    have hD_top_nat : (m + 2) * (2 * m + 3).choose (m + 2) =
        (2 * m + 3) * (2 * m + 2).choose (m + 1) := by
      have h := (Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)).symm
      rw [Nat.mul_comm] at h
      rwa [show 2 * m + 2 + 1 = 2 * m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at h
    have hD_top : (((m + 2 : ℕ) : ℚ) * ((2 * m + 3).choose (m + 2) : ℚ)) =
        (2 * (m : ℚ) + 3) * ((2 * m + 2).choose (m + 1) : ℚ) := by
      exact_mod_cast hD_top_nat
    have hpos1 : ((2 * m + 1).choose (m + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
    have hpos2 : ((2 * m + 2).choose (m + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
    have h2m3 : 2 * (m : ℚ) + 3 ≠ 0 := by positivity
    have hm1q : (m : ℚ) + 1 ≠ 0 := by positivity
    have htop : -4 * ((4 : ℚ) ^ (m + 2 - (m + 2)) * ((2 * (m + 2) - 2).choose (m + 2 - 1) : ℚ) /
        ((2 * ((m + 2 : ℕ) : ℚ) - 1) * (((m + 2 : ℕ) : ℚ) *
          ((2 * (m + 2) - 1).choose (m + 2) : ℚ)))) = -4 / ((2 * (m : ℚ) + 3) ^ 2) := by
      rw [Nat.sub_self, pow_zero, one_mul, show m + 2 - 1 = m + 1 by omega, hc3, hc2, hD_top,
        show 2 * ((m + 2 : ℕ) : ℚ) - 1 = 2 * (m : ℚ) + 3 by push_cast; ring]
      field_simp [hpos2, h2m3]
    have hsum_inner : (2 * (m : ℚ) + 2) / (2 * (m : ℚ) + 3) * ∑ k ∈ Finset.Icc 1 (m + 1),
        (4 : ℚ) ^ (m + 1 - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
          ((2 * (k : ℚ) - 1) * (((m + 1 : ℕ) : ℚ) * ((2 * (m + 1) - 1).choose (m + 1) : ℚ))) =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (4 : ℚ) ^ (m + 2 - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
            ((2 * (k : ℚ) - 1) * (((m + 2 : ℕ) : ℚ) *
              ((2 * (m + 2) - 1).choose (m + 2) : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      rw [hc1, hc2, show m + 2 - k = (m + 1 - k) + 1 by omega, pow_succ, hD_rel]
      push_cast
      have h2k1 : 2 * (k : ℚ) - 1 ≠ 0 := by
        have hk1q : (1 : ℚ) ≤ k := by exact_mod_cast hk1
        linarith
      field_simp [hpos1, h2m3, hm1q, h2k1]
      ring
    have hsum : (2 * (m : ℚ) + 2) / (2 * (m : ℚ) + 3) * (-4 * ∑ k ∈ Finset.Icc 1 (m + 1),
        (4 : ℚ) ^ (m + 1 - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
          ((2 * (k : ℚ) - 1) * (((m + 1 : ℕ) : ℚ) * ((2 * (m + 1) - 1).choose (m + 1) : ℚ)))) =
        -4 * ∑ k ∈ Finset.Icc 1 (m + 1),
          (4 : ℚ) ^ (m + 2 - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
            ((2 * (k : ℚ) - 1) * (((m + 2 : ℕ) : ℚ) *
              ((2 * (m + 2) - 1).choose (m + 2) : ℚ))) := by
      rw [mul_left_comm, hsum_inner]
    rw [show m + 1 + 1 = m + 2 by omega, hsum, htop]
    ring

/-- For every `l : ℕ`, `(Nat.lcmUpto (2 * l - 1) : ℚ) ^ 2 * nesterenkoR 0 l` is an integer
(`den = 1`). -/
theorem den_lcmUpto_sq_mul_nesterenkoR_zero (l : ℕ) :
    ((Nat.lcmUpto (2 * l - 1) : ℚ) ^ 2 * nesterenkoR 0 l).den = 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  · rw [nesterenkoR_zero_left_eq hl, mul_left_comm, Finset.mul_sum]
    refine den_mul_eq_one (by norm_num) (den_sum_eq_one fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkl : k ≤ l := (Finset.mem_Icc.mp hk).2
    have h1 : 2 * k - 1 ∣ Nat.lcmUpto (2 * l - 1) :=
      Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h2 : l * (2 * l - 1).choose l ∣ Nat.lcmUpto (2 * l - 1) :=
      Chebyshev.mul_choose_dvd_lcmUpto (by omega) (by omega)
    have hdvd : (2 * k - 1) * (l * (2 * l - 1).choose l) ∣ Nat.lcmUpto (2 * l - 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_dvd_mul h1 h2
    have hcast : (2 * (k : ℚ) - 1) = ((2 * k - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hrew : (Nat.lcmUpto (2 * l - 1) : ℚ) ^ 2 *
          ((4 : ℚ) ^ (l - k) * ((2 * k - 2).choose (k - 1) : ℚ) /
            ((2 * (k : ℚ) - 1) * ((l : ℚ) * ((2 * l - 1).choose l : ℚ)))) =
        (4 : ℚ) ^ (l - k) * ((2 * k - 2).choose (k - 1) : ℚ) *
          ((Nat.lcmUpto (2 * l - 1) : ℚ) ^ 2 /
            (((2 * k - 1 : ℕ) : ℚ) * ((l : ℚ) * ((2 * l - 1).choose l : ℚ)))) := by
      rw [hcast]
      ring
    rw [hrew]
    refine den_mul_eq_one (den_mul_eq_one (den_pow_eq_one (by norm_num) (l - k))
      (Rat.den_natCast _)) ?_
    simpa only [Nat.cast_pow, Nat.cast_mul] using den_natCast_div_eq_one hdvd

/-- Closed-form formula for `PaperLib.Rat.nesterenkoR n 0`:
$r_{n,0} = \binom{2n}{n} \sum_{k=1}^{n} \frac{4^{k-n}}{(2k-1)^2 \binom{2k-2}{k-1}}$. -/
theorem nesterenkoR_zero_right_eq (n : ℕ) :
    nesterenkoR n 0 =
      ((2 * n).choose n : ℚ) * ∑ k ∈ Finset.Icc 1 n,
        ((4 : ℚ) ^ (n - k))⁻¹ /
          ((2 * (k : ℚ) - 1) ^ 2 * ((2 * k - 2).choose (k - 1) : ℚ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nesterenkoR_succ_zero, ih, show 2 * (n + 1) = 2 * n + 2 by omega,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1),
      mul_add ((2 * n + 2).choose (n + 1) : ℚ)]
    have hC_rel : ((n : ℚ) + 1) * ((2 * n + 2).choose (n + 1) : ℚ) =
        2 * (2 * (n : ℚ) + 1) * ((2 * n).choose n : ℚ) := by
      exact_mod_cast add_one_mul_two_mul_add_two_choose n
    have hpos1 : ((2 * n).choose n : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
    have h2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
    have h2n2 : 2 * (n : ℚ) + 2 ≠ 0 := by positivity
    have htop : ((2 * n + 2).choose (n + 1) : ℚ) *
        (((4 : ℚ) ^ (n + 1 - (n + 1)))⁻¹ /
          ((2 * ((n + 1 : ℕ) : ℚ) - 1) ^ 2 * ((2 * (n + 1) - 2).choose (n + 1 - 1) : ℚ))) =
        4 / ((2 * (n : ℚ) + 2) * (2 * (n : ℚ) + 1)) := by
      rw [Nat.sub_self, pow_zero, inv_one, show n + 1 - 1 = n by omega,
        show 2 * (n + 1) - 2 = 2 * n by omega]
      push_cast
      rw [show 2 * ((n : ℚ) + 1) - 1 = 2 * (n : ℚ) + 1 by ring]
      field_simp [hpos1, h2n1, h2n2]
      linear_combination 2 * hC_rel
    have hsum : (2 * (n : ℚ) + 1) / (2 * (n : ℚ) + 2) *
        (((2 * n).choose n : ℚ) * ∑ k ∈ Finset.Icc 1 n,
          ((4 : ℚ) ^ (n - k))⁻¹ / ((2 * (k : ℚ) - 1) ^ 2 * ((2 * k - 2).choose (k - 1) : ℚ))) =
        ((2 * n + 2).choose (n + 1) : ℚ) * ∑ k ∈ Finset.Icc 1 n,
          ((4 : ℚ) ^ (n + 1 - k))⁻¹ /
            ((2 * (k : ℚ) - 1) ^ 2 * ((2 * k - 2).choose (k - 1) : ℚ)) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      have hpow4 : (4 : ℚ) ^ (n - k) ≠ 0 := by positivity
      have h2k1 : 2 * (k : ℚ) - 1 ≠ 0 := by
        have hk1q : (1 : ℚ) ≤ k := by exact_mod_cast hk1
        linarith
      have hchk : ((2 * k - 2).choose (k - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
      field_simp [h2n2, hpow4, h2k1, hchk]
      linear_combination -2 * (4 : ℚ) ^ (n - k) * hC_rel
    rw [hsum, htop]

/-- For every `n : ℕ`, `(4 : ℚ) ^ n * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * nesterenkoR n 0` is an
integer (`den = 1`). -/
theorem den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR_zero (n : ℕ) :
    ((4 : ℚ) ^ n * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * nesterenkoR n 0).den = 1 := by
  rw [nesterenkoR_zero_right_eq, mul_left_comm, Finset.mul_sum]
  refine den_mul_eq_one (Rat.den_natCast _) (den_sum_eq_one fun k hk ↦ ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hrel : (2 * m + 1) * ((m + 1) * (2 * m + 1).choose (m + 1)) =
      (2 * (m + 1) - 1) ^ 2 * (2 * (m + 1) - 2).choose (m + 1 - 1) := by
    have hch := Nat.add_one_mul_choose_eq (2 * m) m
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) - 2 = 2 * m by omega,
      show m + 1 - 1 = m by omega, sq]
    nlinarith [hch]
  have h1 : 2 * m + 1 ∣ Nat.lcmUpto (2 * n) :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h2 : (m + 1) * (2 * m + 1).choose (m + 1) ∣ Nat.lcmUpto (2 * n) :=
    (Chebyshev.mul_choose_dvd_lcmUpto (by omega) (by omega)).trans
      (Nat.lcmUpto_dvd_lcmUpto (by omega))
  have hdvd : (2 * (m + 1) - 1) ^ 2 * (2 * (m + 1) - 2).choose (m + 1 - 1) ∣
      Nat.lcmUpto (2 * n) ^ 2 := by
    rw [← hrel, sq]
    exact Nat.mul_dvd_mul h1 h2
  have hpow4 : (4 : ℚ) ^ n * ((4 : ℚ) ^ (n - (m + 1)))⁻¹ = (4 : ℚ) ^ (m + 1) := by
    rw [show n = (n - (m + 1)) + (m + 1) by omega, pow_add]
    have hne : (4 : ℚ) ^ (n - (m + 1)) ≠ 0 := by positivity
    field_simp [hne]
    rw [show n - (m + 1) + (m + 1) - (m + 1) = n - (m + 1) by omega]
  have hcast : (2 * ((m + 1 : ℕ) : ℚ) - 1) ^ 2 *
        ((2 * (m + 1) - 2).choose (m + 1 - 1) : ℚ) =
      (((2 * (m + 1) - 1) ^ 2 * (2 * (m + 1) - 2).choose (m + 1 - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hrew : (4 : ℚ) ^ n * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 *
        (((4 : ℚ) ^ (n - (m + 1)))⁻¹ /
          ((2 * ((m + 1 : ℕ) : ℚ) - 1) ^ 2 * ((2 * (m + 1) - 2).choose (m + 1 - 1) : ℚ))) =
      (4 : ℚ) ^ (m + 1) *
        ((Nat.lcmUpto (2 * n) : ℚ) ^ 2 /
          (((2 * (m + 1) - 1) ^ 2 * (2 * (m + 1) - 2).choose (m + 1 - 1) : ℕ) : ℚ)) := by
    rw [← hcast, ← hpow4]
    ring
  rw [hrew]
  refine den_mul_eq_one (den_pow_eq_one (by norm_num) (m + 1)) ?_
  simpa only [Nat.cast_pow] using den_natCast_div_eq_one hdvd

/-- For all `i, j ≤ N`, `(4 : ℚ) ^ i * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 * nesterenkoR i j` is an
integer (`den = 1`). -/
theorem den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR {i j N : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    ((4 : ℚ) ^ i * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 * nesterenkoR i j).den = 1 := by
  induction i generalizing j with
  | zero =>
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj0
    · simp
    · have hdvd : Nat.lcmUpto (2 * j - 1) ∣ Nat.lcmUpto (2 * N) :=
        Nat.lcmUpto_dvd_lcmUpto (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hrewrite : (4 : ℚ) ^ 0 * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 * nesterenkoR 0 j =
          (q : ℚ) ^ 2 * ((Nat.lcmUpto (2 * j - 1) : ℚ) ^ 2 * nesterenkoR 0 j) := by
        rw [hq]
        push_cast
        ring
      rw [hrewrite]
      exact den_mul_eq_one (den_pow_eq_one (Rat.den_natCast _) 2)
        (den_lcmUpto_sq_mul_nesterenkoR_zero j)
  | succ i ih =>
    cases j with
    | zero =>
      have hdvd : Nat.lcmUpto (2 * (i + 1)) ∣ Nat.lcmUpto (2 * N) :=
        Nat.lcmUpto_dvd_lcmUpto (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hrewrite : (4 : ℚ) ^ (i + 1) * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 *
            nesterenkoR (i + 1) 0 =
          (q : ℚ) ^ 2 * ((4 : ℚ) ^ (i + 1) * (Nat.lcmUpto (2 * (i + 1)) : ℚ) ^ 2 *
            nesterenkoR (i + 1) 0) := by
        rw [hq]
        push_cast
        ring
      rw [hrewrite]
      exact den_mul_eq_one (den_pow_eq_one (Rat.den_natCast _) 2)
        (den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR_zero (i + 1))
    | succ j =>
      rw [nesterenkoR_succ_succ]
      have hi_le : i ≤ N := by omega
      have hj_le : j ≤ N := by omega
      have h1 : 2 * i + 1 ∣ Nat.lcmUpto (2 * N) :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have h2 : 2 * j + 1 ∣ Nat.lcmUpto (2 * N) :=
        Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hdvd : (2 * i + 1) * (2 * j + 1) ∣ Nat.lcmUpto (2 * N) ^ 2 := by
        rw [sq]
        exact Nat.mul_dvd_mul h1 h2
      have hsplit : (4 : ℚ) ^ (i + 1) * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 *
            (nesterenkoR i (j + 1) - nesterenkoR i j -
              4 / ((2 * (i : ℚ) + 1) * (2 * (j : ℚ) + 1))) =
          4 * ((4 : ℚ) ^ i * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 * nesterenkoR i (j + 1)) -
            4 * ((4 : ℚ) ^ i * (Nat.lcmUpto (2 * N) : ℚ) ^ 2 * nesterenkoR i j) -
            (4 : ℚ) ^ (i + 2) * ((Nat.lcmUpto (2 * N) : ℚ) ^ 2 /
              ((2 * (i : ℚ) + 1) * (2 * (j : ℚ) + 1))) := by
        rw [pow_succ, pow_succ (4 : ℚ) (i + 1)]
        ring
      rw [hsplit]
      refine den_sub_eq_one (den_sub_eq_one
        (den_mul_eq_one (by norm_num) (ih hi_le hj))
        (den_mul_eq_one (by norm_num) (ih hi_le hj_le))) ?_
      refine den_mul_eq_one (den_pow_eq_one (by norm_num) (i + 2)) ?_
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        den_natCast_div_eq_one hdvd

end NesterenkoRClosedForms

section MainDenominators

/-- **Main denominator bound for $v_n$**: for every `n : ℕ`,
`(4 : ℚ) ^ (2 * n) * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * nesterenkoConstTerm n` is an integer
(`den = 1`). -/
theorem den_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm (n : ℕ) :
    ((4 : ℚ) ^ (2 * n) * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 *
      nesterenkoConstTerm n).den = 1 := by
  rw [nesterenkoConstTerm_def, Finset.mul_sum]
  refine den_sum_eq_one fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsplit : (4 : ℚ) ^ (2 * n) * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 *
        (nesterenkoLagrange n l * nesterenkoR n l) =
      ((4 : ℚ) ^ n * nesterenkoLagrange n l) *
        ((4 : ℚ) ^ n * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * nesterenkoR n l) := by
    rw [two_mul, pow_add]
    ring
  rw [hsplit]
  exact den_mul_eq_one (den_four_pow_mul_nesterenkoLagrange n l)
    (den_four_pow_mul_lcmUpto_sq_mul_nesterenkoR le_rfl hln)

/-- Integer witness showing `(4 : ℚ) ^ (2 * n) * PaperLib.Rat.nesterenkoCoeff n` is an
integer. -/
theorem exists_int_four_pow_two_mul_nesterenkoCoeff (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = (4 : ℚ) ^ (2 * n) * nesterenkoCoeff n :=
  ⟨_, Rat.intCast_num_of_den_eq_one (den_four_pow_two_mul_nesterenkoCoeff n)⟩

/-- Integer witness showing
`(4 : ℚ) ^ (2 * n) * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * PaperLib.Rat.nesterenkoConstTerm n`
is an integer. -/
theorem exists_int_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm (n : ℕ) :
    ∃ z : ℤ,
      (z : ℚ) = (4 : ℚ) ^ (2 * n) * (Nat.lcmUpto (2 * n) : ℚ) ^ 2 * nesterenkoConstTerm n :=
  ⟨_, Rat.intCast_num_of_den_eq_one
    (den_four_pow_two_mul_lcmUpto_sq_mul_nesterenkoConstTerm n)⟩

end MainDenominators

end Rat

end PaperLib
