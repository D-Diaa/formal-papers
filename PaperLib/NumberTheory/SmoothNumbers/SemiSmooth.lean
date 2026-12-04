module

public import PaperLib.NumberTheory.SmoothNumbers.FriedlanderDensity
public import PaperLib.NumberTheory.SmoothNumbers.SemiSmoothDiscretization

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.Complex.Exponential

/-!
# Quantitative Semi-Smooth Counting Asymptotics

This module establishes Friedlander's unconditional quantitative counting asymptotic for
semi-smooth positive integers $\{1 \le n \le X : p \mid n \implies z < p \le y\}$
(`Friedlander 1976`, Theorem 1(B)) and its growing-$u$ Dickman lower bounds:
* `Nat.exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le`: uniform quantitative
  bound $\bigl|\Phi(X, X^{1/u}, X^{1/v}) - (X / \log(X^{1/v})) \sigma(u, v)\bigr| \le
  C\, v^4 X / (\log(X^{1/v}))^2$ for $u_0 \le u < v$ and $X^{1/v} \ge e^4$;
* `Nat.exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le`: compact-$(u, v)$ bound with
  error $O_{u_0, V}(X / (\log(X^{1/v}))^2)$;
* `Nat.tendsto_semiSmoothCount_div_atTop`: fixed-$(u, v)$ asymptotic
  $\Phi(X, X^{1/u}, X^{1/v}) / (X / \log(X^{1/v})) \to \sigma(u, v)$;
* `Nat.exists_semiSmoothCount_ge_dickmanRho` and
  `Nat.exists_card_erase_one_semiSmoothUpTo_ge_dickmanRho`: growing-$u$ Dickman lower bounds
  along $v = \alpha u$ via `exists_dickmanRho_mul_rpow_le_friedlanderSigma`.

## Main declarations

- `Nat.exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le`,
  `Nat.exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le`: quantitative semi-smooth
  counting asymptotics
- `Nat.tendsto_semiSmoothCount_div_atTop`: fixed-$(u, v)$ semi-smooth density limit
- `Nat.exists_semiSmoothCount_ge_dickmanRho`,
  `Nat.exists_card_erase_one_semiSmoothUpTo_ge_dickmanRho`: growing-$u$ Dickman lower bounds
-/

@[expose] public section

open Filter Finset
open scoped Topology

/-! ### Quantitative Semi-Smooth Counting Asymptotics and Dickman Lower Bounds -/

section SemiSmoothAsymptotics

namespace Nat

open SemiSmoothInternal

/-- **Friedlander's uniform quantitative semi-smooth counting theorem**: for any $u_0 > 1$, there
exists $C > 0$ depending only on $u_0$ such that for all $u_0 \le u < v$ and $X \ge 2$ with
$X^{1 / v} \ge e^4$,
$$\left|\Phi\bigl(X, X^{1 / u}, X^{1 / v}\bigr) -
  \frac{X}{\log(X^{1 / v})} \sigma(u, v)\right| \le
  \frac{C\, v^4\, X}{(\log(X^{1 / v}))^2}.$$ -/
theorem exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le {u₀ : ℝ} (hu₀ : 1 < u₀) :
    ∃ C > 0, ∀ {u v X : ℝ}, u₀ ≤ u → u < v → 2 ≤ X → Real.exp 4 ≤ X ^ (1 / v) →
      |(semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) -
          (X / Real.log (X ^ (1 / v))) * friedlanderSigma u v| ≤
        C * v ^ 4 * X / (Real.log (X ^ (1 / v))) ^ 2 := by
  obtain ⟨C_π, hC_π_pos, hπ⟩ := Chebyshev.exists_abs_primeCounting_sub_div_log_le
  let η : ℝ := (1 - 1 / u₀) / 2; let C1 : ℝ := 12 + 1 / η ^ 2
  let C2 : ℝ := 2400 * Real.exp 9; let C3 : ℝ := (C_π * 9 + 2 * (C_π + 1) ^ 2) * Real.exp 8
  let C4 : ℝ := 5590 * Real.exp 12
  refine ⟨C1 + C2 + C3 + C4, by positivity, fun {u v X} hu huv hX hz ↦ ?_⟩
  set z : ℝ := X ^ (1 / v); set y : ℝ := X ^ (1 / u)
  set P := (Finset.Ioc ⌊z⌋₊ ⌊y⌋₊).filter Nat.Prime
  set M := ∑ p ∈ P, (1 / (p : ℝ)); set L := Real.log (v / u)
  have hu1 : 1 < u := hu₀.trans_le hu; have hu0 : 0 < u := zero_lt_one.trans hu1
  have hv0 : 0 < v := hu0.trans huv; have hv1 : 1 < v := hu1.trans huv
  have hX1 : 1 < X := one_lt_two.trans_le hX; have hX0 : 0 < X := zero_lt_one.trans hX1
  have hlX_pos : 0 < Real.log X := Real.log_pos hX1
  have hlz4 : 4 ≤ Real.log z := by simpa using Real.log_le_log (Real.exp_pos 4) hz
  have hlz_eq : Real.log z = Real.log X / v := by dsimp [z]; rw [Real.log_rpow hX0]; ring
  have hP_prime : ∀ p ∈ P, p.Prime := fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have hvu_pos : 0 < v / u := _root_.div_pos hv0 hu0
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hu0).mpr huv.le)
  have hL_le_vu : L ≤ v / u := by
    have hlog := Real.log_le_sub_one_of_pos hvu_pos; dsimp [L]; linarith only [hlog]
  have hvu_le_v : v / u ≤ v := _root_.div_le_self hv0.le hu1.le
  have hM_le : M ≤ L + 8 := primeInvSum_le_log_add hu1 huv hX hz
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hexp_L : Real.exp L = v / u := Real.exp_log hvu_pos
  set T1 : ℝ := (semiSmoothCount X y z : ℝ) - ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, ((sqfreeK P k X).card : ℝ)
  set T2 : ℝ := ∑ k ∈ Finset.Icc 2 ⌊v⌋₊,
    (((sqfreeK P k X).card : ℝ) - (tupleCount P k X : ℝ) / (k.factorial : ℝ))
  set T3 : ℝ := ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) *
    ((tupleCount P k X : ℝ) - (X / Real.log X) * discreteSimplex P X u v k 0)
  set T4 : ℝ := ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) * (X / Real.log X) *
    (discreteSimplex P X u v k 0 - friedlanderSimplexAux k u v 0)
  have hT1 : |T1| ≤ C1 * X / (Real.log z) ^ 2 :=
    abs_semiSmoothCount_sub_sum_sqfreeK_le hu₀ hu huv hX hz
  have hT2 : |T2| ≤ C2 * v ^ 3 * X / (Real.log z) ^ 2 := by
    have hsum_le : |T2| ≤ ∑ m ∈ Finset.range (⌊v⌋₊ - 1),
        (2 * X * (M + 1) ^ 2 * (12 / (Real.log z) ^ 2)) * ((M + 1) ^ m / (m.factorial : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_Icc_two_eq_sum_range _ hv1.le]; refine Finset.sum_le_sum fun m _ ↦ ?_
      have hk_pos : (0 : ℝ) < (m + 2).factorial := by positivity
      have hdiff_nn : 0 ≤ (tupleCount P (m + 2) X : ℝ) / ((m + 2).factorial : ℝ) -
          ((sqfreeK P (m + 2) X).card : ℝ) := by
        rw [sub_nonneg, le_div_iff₀ hk_pos, mul_comm]
        exact_mod_cast factorial_mul_card_sqfreeK_le hP_prime (m + 2) hX0.le
      have hm2_le : ((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2).factorial : ℝ) ≤ 2 / (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith only
        nlinarith only [hsq, show (0 : ℝ) < m.factorial by positivity]
      calc |((sqfreeK P (m + 2) X).card : ℝ) -
              (tupleCount P (m + 2) X : ℝ) / ((m + 2).factorial : ℝ)|
          = (1 / ((m + 2).factorial : ℝ)) * ((tupleCount P (m + 2) X : ℝ) -
              ((m + 2).factorial : ℝ) * ((sqfreeK P (m + 2) X).card : ℝ)) := by
            rw [abs_sub_comm, abs_of_nonneg hdiff_nn]; field_simp [hk_pos.ne']
        _ ≤ (1 / ((m + 2).factorial : ℝ)) *
              (((m + 2 : ℕ) : ℝ) ^ 2 * X * (M + 1) ^ (m + 2) * (12 / (Real.log z) ^ 2)) :=
            mul_le_mul_of_nonneg_left ((tupleCount_sub_factorial_le hP_prime (m + 2) hX0.le).trans
              (mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le hz) (by positivity))) (by positivity)
        _ = (((m + 2 : ℕ) : ℝ) ^ 2 / ((m + 2).factorial : ℝ)) *
              (X * (M + 1) ^ 2 * (12 / (Real.log z) ^ 2)) * (M + 1) ^ m := by
            rw [pow_add]; ring
        _ ≤ (2 * X * (M + 1) ^ 2 * (12 / (Real.log z) ^ 2)) * ((M + 1) ^ m / (m.factorial : ℝ)) :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2_le (by positivity))
              (by positivity)).trans_eq (by ring)
    have hexp_M1 : Real.exp (M + 1) ≤ Real.exp 9 * v :=
      ((Real.exp_le_exp.mpr (by linarith only [hM_le] : M + 1 ≤ L + 9)).trans_eq
        (by rw [add_comm, Real.exp_add, hexp_L])).trans
        (mul_le_mul_of_nonneg_left hvu_le_v (by positivity))
    have hM1_sq : (M + 1) ^ 2 ≤ (10 * v) ^ 2 :=
      sq_le_sq' (by linarith only [hM_nn, hv0]) (by linarith only [hM_le, hL_le_vu, hvu_le_v, hv1])
    calc |T2| ≤ (2 * X * (M + 1) ^ 2 * (12 / (Real.log z) ^ 2)) *
            ∑ m ∈ Finset.range (⌊v⌋₊ - 1), (M + 1) ^ m / (m.factorial : ℝ) :=
          hsum_le.trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * X * (10 * v) ^ 2 * (12 / (Real.log z) ^ 2)) * (Real.exp 9 * v) :=
          (mul_le_mul_of_nonneg_left
            (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)).trans
            (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM1_sq (by positivity)) (by positivity))
              hexp_M1 (Real.exp_nonneg _) (by positivity))
      _ = C2 * v ^ 3 * X / (Real.log z) ^ 2 := by dsimp [C2]; ring
  have hT3 : |T3| ≤ C3 * v ^ 2 * X / (Real.log z) ^ 2 := by
    have hreidx : |T3| ≤ ∑ m ∈ Finset.range (⌊v⌋₊ - 1), (1 / ((m + 2).factorial : ℝ)) *
          ((C_π * M + 2 * (C_π + 1) ^ 2) * M ^ m * (X / (Real.log z) ^ 2) * 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_Icc_two_eq_sum_range _ hv1.le]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hbd := abs_tupleCount_sub_discreteSimplex_le hu1 huv hX hz hC_π_pos hπ m
        (D₀ := 1) one_pos
      simp only [div_one, Real.log_one, zero_div] at hbd
      exact mul_le_mul_of_nonneg_left hbd (by positivity)
    have hsum_bd : ∑ m ∈ Finset.range (⌊v⌋₊ - 1), (1 / ((m + 2).factorial : ℝ)) *
          ((C_π * M + 2 * (C_π + 1) ^ 2) * M ^ m * (X / (Real.log z) ^ 2) * 1) ≤
        ((C_π * M + 2 * (C_π + 1) ^ 2) * (X / (Real.log z) ^ 2)) * Real.exp M :=
      (Finset.sum_le_sum fun m _ ↦ (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.factorial_le (Nat.le_add_right m 2) :
            (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ)))
        (by positivity)).trans_eq (by ring)).trans ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hM_nn _) (by positivity)))
    have hexp_M : Real.exp M ≤ Real.exp 8 * v :=
      ((Real.exp_le_exp.mpr hM_le).trans_eq (by rw [add_comm, Real.exp_add, hexp_L])).trans
        (mul_le_mul_of_nonneg_left hvu_le_v (by positivity))
    have hcoef : C_π * M + 2 * (C_π + 1) ^ 2 ≤ (C_π * 9 + 2 * (C_π + 1) ^ 2) * v := by
      have hM_9v : M ≤ 9 * v := by linarith only [hM_le, hL_le_vu, hvu_le_v, hv1]
      have h1 : C_π * M ≤ (C_π * 9) * v := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hM_9v hC_π_pos.le
      have h2 : 2 * (C_π + 1) ^ 2 ≤ 2 * (C_π + 1) ^ 2 * v :=
        le_mul_of_one_le_right (by positivity) hv1.le
      linarith only [h1, h2]
    exact (hreidx.trans hsum_bd).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) hexp_M
      (Real.exp_nonneg _) (by positivity)).trans_eq (by dsimp [C3]; ring))
  have hT4 : |T4| ≤ C4 * v ^ 4 * X / (Real.log z) ^ 2 := by
    set R : ℝ := L + 12
    have hreidx : |T4| ≤ ∑ m ∈ Finset.range (⌊v⌋₊ - 1), (1 / ((m + 2).factorial : ℝ)) *
          (X / Real.log X) * (430 * ((m + 1 : ℕ) : ℝ) * v ^ 4 * R ^ (m + 1) / Real.log X) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [sum_Icc_two_eq_sum_range _ hv1.le]; refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (abs_discreteSimplex_sub_friedlanderSimplexAux_le hu1 huv hX hz m 0) (by positivity)
    have hfac_m1 : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) / ((m + 2).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) :=
      fun m ↦ by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith only
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm1, show (0 : ℝ) < m.factorial by positivity]
    have hX_log_sq : X / (Real.log X) ^ 2 = (1 / v ^ 2) * (X / (Real.log z) ^ 2) := by
      rw [hlz_eq]; field_simp [hv0.ne', hlX_pos.ne']
    have hexp_R : Real.exp R ≤ Real.exp 12 * v :=
      (le_of_eq (by dsimp [R]; rw [add_comm, Real.exp_add, hexp_L])).trans
        (mul_le_mul_of_nonneg_left hvu_le_v (by positivity))
    calc |T4| ≤ (430 * v ^ 4 * R * (X / (Real.log X) ^ 2)) *
            ∑ m ∈ Finset.range (⌊v⌋₊ - 1), R ^ m / (m.factorial : ℝ) := by
          refine (hreidx.trans (Finset.sum_le_sum fun m _ ↦ ?_)).trans_eq
            (Finset.mul_sum _ _ _).symm
          exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right (hfac_m1 m)
            (by positivity : 0 ≤ 430 * v ^ 4 * R ^ (m + 1) * (X / (Real.log X) ^ 2))).trans_eq
            (by rw [pow_succ R m]; ring))
      _ ≤ (430 * v ^ 4 * (13 * v) * ((1 / v ^ 2) * (X / (Real.log z) ^ 2))) *
            (Real.exp 12 * v) := by
          refine (mul_le_mul_of_nonneg_left
            (Real.sum_le_exp_of_nonneg (by dsimp [R]; linarith only [hL_nn]) _)
            (by positivity)).trans ?_
          rw [← hX_log_sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by dsimp [R]; linarith only [hL_le_vu, hvu_le_v, hv1]) (by positivity))
            (by positivity)) hexp_R (Real.exp_nonneg _) (by positivity)
      _ = C4 * v ^ 4 * X / (Real.log z) ^ 2 := by dsimp [C4]; field_simp [hv0.ne']; ring
  have hsigma_eq : (X / Real.log z) * friedlanderSigma u v =
      ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, (1 / (k.factorial : ℝ)) * (X / Real.log X) *
        friedlanderSimplexAux k u v 0 := by
    rw [friedlanderSigma_of_lt hu1 huv,
      show (X / Real.log z) * (1 / v * ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, _) =
        (X / Real.log X) * ∑ k ∈ Finset.Icc 2 ⌊v⌋₊, _ by
        rw [hlz_eq]; field_simp [hv0.ne', hlX_pos.ne'], Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : (semiSmoothCount X y z : ℝ) - (X / Real.log z) * friedlanderSigma u v =
      T1 + T2 + T3 + T4 := by
    dsimp only [T1, T2, T3, T4]
    rw [hsigma_eq, add_assoc ((semiSmoothCount X y z : ℝ) - _),
      add_assoc ((semiSmoothCount X y z : ℝ) - _),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hzero : ∀ k, (((sqfreeK P k X).card : ℝ) - (tupleCount P k X : ℝ) / (k.factorial : ℝ)) +
        (1 / (k.factorial : ℝ)) * ((tupleCount P k X : ℝ) -
          (X / Real.log X) * discreteSimplex P X u v k 0) +
        (1 / (k.factorial : ℝ)) * (X / Real.log X) *
          (discreteSimplex P X u v k 0 - friedlanderSimplexAux k u v 0) =
        ((sqfreeK P k X).card : ℝ) - (1 / (k.factorial : ℝ)) * (X / Real.log X) *
          friedlanderSimplexAux k u v 0 := fun _ ↦ by ring
    simp_rw [hzero, Finset.sum_sub_distrib]; ring
  have hv4 : (1 : ℝ) ≤ v ^ 4 := one_le_pow₀ hv1.le
  have hC1 : C1 * X ≤ C1 * v ^ 4 * X := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hv4) hX0.le
  have hC2 : C2 * v ^ 3 * X ≤ C2 * v ^ 4 * X := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv1.le (by omega)) (by positivity)) hX0.le
  have hC3 : C3 * v ^ 2 * X ≤ C3 * v ^ 4 * X := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv1.le (by omega)) (by positivity)) hX0.le
  have htri : |T1 + T2 + T3 + T4| ≤ |T1| + |T2| + |T3| + |T4| := by
    linarith [abs_add_le (T1 + T2 + T3) T4, abs_add_le (T1 + T2) T3, abs_add_le T1 T2]
  have hsum_num : C1 * X + C2 * v ^ 3 * X + C3 * v ^ 2 * X + C4 * v ^ 4 * X ≤
      (C1 + C2 + C3 + C4) * v ^ 4 * X := by
    linarith
  rw [hsplit]
  have hsum_T : |T1| + |T2| + |T3| + |T4| ≤
      C1 * X / (Real.log z) ^ 2 + C2 * v ^ 3 * X / (Real.log z) ^ 2 +
        C3 * v ^ 2 * X / (Real.log z) ^ 2 + C4 * v ^ 4 * X / (Real.log z) ^ 2 := by
    linarith
  refine (htri.trans hsum_T).trans ?_
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right hsum_num (by positivity)

/-- **Friedlander's quantitative semi-smooth counting theorem on compact $(u, v)$ ranges**: for any
$u_0 > 1$ and $V \in \mathbb{R}$, there exists $C > 0$ depending only on $u_0$ and $V$ such that
for all $u_0 \le u < v \le V$ and $X \ge 2$ with $X^{1 / v} \ge e^4$,
$$\left|\Phi\bigl(X, X^{1 / u}, X^{1 / v}\bigr) -
  \frac{X}{\log(X^{1 / v})} \sigma(u, v)\right| \le
  \frac{C\, X}{(\log(X^{1 / v}))^2}.$$ -/
theorem exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le {u₀ : ℝ} (hu₀ : 1 < u₀) (V : ℝ) :
    ∃ C > 0, ∀ {u v X : ℝ}, u₀ ≤ u → u < v → v ≤ V → 2 ≤ X → Real.exp 4 ≤ X ^ (1 / v) →
      |(semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) -
          (X / Real.log (X ^ (1 / v))) * friedlanderSigma u v| ≤
        C * X / (Real.log (X ^ (1 / v))) ^ 2 := by
  obtain ⟨C, hC_pos, hbd⟩ := exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le hu₀
  refine ⟨C * (max V 1) ^ 4, by positivity, fun {u v X} hu huv hvV hX hz ↦ ?_⟩
  have hv_nn : 0 ≤ v := (zero_lt_one.trans (hu₀.trans_le hu)).le.trans huv.le
  exact (hbd hu huv hX hz).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_nn (hvV.trans (le_max_left _ _)) 4) hC_pos.le)
    (zero_le_two.trans hX)) (by positivity))

/-- **Fixed-$(u, v)$ asymptotic for semi-smooth integers** (`Friedlander 1976`): for any fixed
$1 < u < v$,
$$\frac{\Phi\bigl(X, X^{1 / u}, X^{1 / v}\bigr)}{X / \log(X^{1 / v})} \longrightarrow \sigma(u, v)
  \qquad (X \to \infty).$$ -/
theorem tendsto_semiSmoothCount_div_atTop {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    Tendsto (fun X : ℝ ↦
        (semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) / (X / Real.log (X ^ (1 / v))))
      atTop (𝓝 (friedlanderSigma u v)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le hu
  have hv0 : 0 < v := (zero_lt_one.trans hu).trans huv
  have hlogz_top : Tendsto (fun X : ℝ ↦ Real.log (X ^ (1 / v))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop (one_div_pos.mpr hv0))
  have hz_ev : ∀ᶠ X : ℝ in atTop, Real.exp 4 ≤ X ^ (1 / v) :=
    (tendsto_rpow_atTop (one_div_pos.mpr hv0)).eventually (eventually_ge_atTop _)
  have hsub : Tendsto (fun X : ℝ ↦
      (semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) / (X / Real.log (X ^ (1 / v))) -
        friedlanderSigma u v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun X : ℝ ↦ C * v ^ 4 / Real.log (X ^ (1 / v))) ?_
      (tendsto_const_nhds.div_atTop hlogz_top)
    filter_upwards [eventually_ge_atTop (2 : ℝ), hz_ev] with X hX hz
    have hX0 : 0 < X := by linarith
    have hlz_pos : 0 < Real.log (X ^ (1 / v)) := by
      have : 4 ≤ Real.log (X ^ (1 / v)) := by simpa using Real.log_le_log (Real.exp_pos 4) hz
      linarith
    have hX_div_pos : 0 < X / Real.log (X ^ (1 / v)) := _root_.div_pos hX0 hlz_pos
    have heq : (semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) /
          (X / Real.log (X ^ (1 / v))) - friedlanderSigma u v =
        ((semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) -
          (X / Real.log (X ^ (1 / v))) * friedlanderSigma u v) / (X / Real.log (X ^ (1 / v))) := by
      field_simp [hX0.ne', hlz_pos.ne']
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hX_div_pos, div_le_div_iff₀ hX_div_pos hlz_pos]
    calc |(semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / v)) : ℝ) -
            (X / Real.log (X ^ (1 / v))) * friedlanderSigma u v| * Real.log (X ^ (1 / v))
        ≤ (C * v ^ 4 * X / (Real.log (X ^ (1 / v))) ^ 2) * Real.log (X ^ (1 / v)) :=
          mul_le_mul_of_nonneg_right (hbd le_rfl huv hX hz) hlz_pos.le
      _ = C * v ^ 4 * (X / Real.log (X ^ (1 / v))) := by field_simp [hlz_pos.ne']
  simpa using hsub.add_const (friedlanderSigma u v)

/-- **Growing-$u$ Dickman lower bound for semi-smooth integers**: for any fixed $\alpha > 1$, there
exist $u_0 > 2$, $c_0 \ge 1$, $c > 0$, and $C \ge 4$ such that for all $u \ge u_0$ and $X \ge 1$
satisfying $C u^4 \le \log(X^{1 / (\alpha u)})\, \rho(u)\, c_0^{-u}$,
$$c\, \frac{X}{\log(X^{1 / (\alpha u)})}\, \rho(u)\, c_0^{-u} \le
  \Phi\bigl(X, X^{1 / u}, X^{1 / (\alpha u)}\bigr).$$ -/
theorem exists_semiSmoothCount_ge_dickmanRho {α : ℝ} (hα : 1 < α) :
    ∃ u₀ > 2, ∃ c₀ ≥ 1, ∃ c > 0, ∃ C ≥ 4,
      ∀ {u X : ℝ}, u₀ ≤ u → 1 ≤ X →
        C * u ^ 4 ≤ Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u)) →
        c * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) ≤
          (semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / (α * u))) : ℝ) := by
  obtain ⟨u₀, hu₀2, c₀, hc₀1, hσ⟩ := exists_dickmanRho_mul_rpow_le_friedlanderSigma hα
  obtain ⟨C₁, _, hbd⟩ := exists_abs_semiSmoothCount_sub_mul_friedlanderSigma_le_of_le
    (one_lt_two.trans hu₀2)
  set C : ℝ := max 4 (2 * C₁ * α ^ 4)
  refine ⟨u₀, hu₀2, c₀, hc₀1, 1 / 2, by norm_num, C, le_max_left _ _, fun {u X} hu hX1 hthr ↦ ?_⟩
  have hu2 : 2 < u := hu₀2.trans_le hu; have hu0 : 0 < u := by linarith
  have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hprod_le1 : dickmanRho u * c₀ ^ (-u) ≤ 1 := (mul_le_of_le_one_right (dickmanRho_nonneg u)
    (Real.rpow_le_one_of_one_le_of_nonpos hc₀1 (by linarith : -u ≤ 0))).trans (dickmanRho_le_one u)
  have hCu4 : 64 ≤ C * u ^ 4 := by
    have : 4 ≤ u ^ 2 := by nlinarith
    have : 16 ≤ u ^ 4 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring]
    have := le_max_left (4 : ℝ) (2 * C₁ * α ^ 4); nlinarith
  have hlz_nn : 0 ≤ Real.log (X ^ (1 / (α * u))) :=
    Real.log_nonneg (Real.one_le_rpow hX1 (_root_.div_nonneg zero_le_one (by positivity)))
  have hlz64 : 64 ≤ Real.log (X ^ (1 / (α * u))) :=
    hCu4.trans (hthr.trans ((mul_le_mul_of_nonneg_left hprod_le1 hlz_nn).trans_eq (mul_one _)))
  have hlz_pos : 0 < Real.log (X ^ (1 / (α * u))) := by linarith
  have hz : Real.exp 4 ≤ X ^ (1 / (α * u)) := by
    rw [← Real.log_le_log_iff (Real.exp_pos 4) (Real.rpow_pos_of_pos hX0 _), Real.log_exp]; linarith
  have hX2 : 2 ≤ X := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hX1
      (show 1 / (α * u) ≤ 1 by rw [div_le_one (by positivity)]; nlinarith)
    rw [Real.rpow_one] at h1; linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hdiff := (abs_le.mp (hbd hu (lt_mul_of_one_lt_left hu0 hα) hX2 hz)).1
  have herr_le : C₁ * (α * u) ^ 4 * X / (Real.log (X ^ (1 / (α * u)))) ^ 2 ≤
      (1 / 2) * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) := by
    have hC₁_le : 2 * C₁ * α ^ 4 * u ^ 4 ≤
        Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u)) :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hthr
    have hmain : C₁ * (α * u) ^ 4 ≤
        (1 / 2) * Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u)) := by linarith
    calc C₁ * (α * u) ^ 4 * X / (Real.log (X ^ (1 / (α * u)))) ^ 2
        = (C₁ * (α * u) ^ 4) * (X / (Real.log (X ^ (1 / (α * u)))) ^ 2) := by ring
      _ ≤ ((1 / 2) * Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u))) *
            (X / (Real.log (X ^ (1 / (α * u)))) ^ 2) :=
          mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = (1 / 2) * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) := by
          field_simp [hlz_pos.ne']
  have hsig := mul_le_mul_of_nonneg_left (hσ u hu) (_root_.div_nonneg hX0.le hlz_pos.le)
  linarith

/-- **Growing-$u$ Dickman lower bound for semi-smooth integers excluding $1$**: under the same
hypotheses as `Nat.exists_semiSmoothCount_ge_dickmanRho`,
$$c\, \frac{X}{\log(X^{1 / (\alpha u)})}\, \rho(u)\, c_0^{-u} \le
  \bigl|\mathrm{semiSmoothUpTo}\bigl(X, X^{1 / u}, X^{1 / (\alpha u)}\bigr) \setminus \{1\}\bigr|.$$
-/
theorem exists_card_erase_one_semiSmoothUpTo_ge_dickmanRho {α : ℝ} (hα : 1 < α) :
    ∃ u₀ > 2, ∃ c₀ ≥ 1, ∃ c > 0, ∃ C ≥ 4,
      ∀ {u X : ℝ}, u₀ ≤ u → 1 ≤ X →
        C * u ^ 4 ≤ Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u)) →
        c * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) ≤
          (((semiSmoothUpTo X (X ^ (1 / u)) (X ^ (1 / (α * u)))).erase 1).card : ℝ) := by
  obtain ⟨u₀, hu₀2, c₀, hc₀1, c, hc_pos, C, hC4, hbd⟩ := exists_semiSmoothCount_ge_dickmanRho hα
  set K := max (2 / c) C
  refine ⟨u₀, hu₀2, c₀, hc₀1, c / 2, by positivity, K, hC4.trans (le_max_right _ _),
    fun {u X} hu hX1 hthr ↦ ?_⟩
  have h1 := hbd hu hX1 ((mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hthr)
  have hu2 : 2 < u := hu₀2.trans_le hu; have hX0 : 0 < X := zero_lt_one.trans_le hX1
  have hprod_le1 : dickmanRho u * c₀ ^ (-u) ≤ 1 := (mul_le_of_le_one_right (dickmanRho_nonneg u)
    (Real.rpow_le_one_of_one_le_of_nonpos hc₀1 (by linarith : -u ≤ 0))).trans (dickmanRho_le_one u)
  have hlz_nn : 0 ≤ Real.log (X ^ (1 / (α * u))) :=
    Real.log_nonneg (Real.one_le_rpow hX1 (_root_.div_nonneg zero_le_one (by positivity)))
  have hlz16 : 64 ≤ Real.log (X ^ (1 / (α * u))) := by
    have : 4 ≤ u ^ 2 := by nlinarith
    have : 16 ≤ u ^ 4 := by nlinarith [show u ^ 4 = (u ^ 2) ^ 2 by ring]
    have : 4 ≤ K := hC4.trans (le_max_right _ _)
    have : K * u ^ 4 ≤ Real.log (X ^ (1 / (α * u))) :=
      hthr.trans ((mul_le_mul_of_nonneg_left hprod_le1 hlz_nn).trans_eq (mul_one _))
    nlinarith
  have hlz_pos : 0 < Real.log (X ^ (1 / (α * u))) := by linarith
  have hX_ge : (Real.log (X ^ (1 / (α * u)))) ^ 2 ≤ X := by
    have hz_le_X : (X ^ (1 / (α * u))) ^ 2 ≤ X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; refine Real.rpow_le_self_of_one_le hX1 ?_
      rw [Nat.cast_ofNat, one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
    have hexp_le_z : Real.log (X ^ (1 / (α * u))) ≤ X ^ (1 / (α * u)) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0 (1 / (α * u)))]
    exact (sq_le_sq' (by linarith) hexp_le_z).trans hz_le_X
  have hterm_ge :
      1 ≤ (c / 2) * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) := by
    have hprod_ge : 2 / c ≤ Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u)) :=
      (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith : 1 ≤ u))).trans
        ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hthr)
    have hX_div : Real.log (X ^ (1 / (α * u))) ≤ X / Real.log (X ^ (1 / (α * u))) :=
      (le_div_iff₀ hlz_pos).mpr (by rw [← sq]; exact hX_ge)
    calc (1 : ℝ) = (c / 2) * (2 / c) := by field_simp [hc_pos.ne']
      _ ≤ (c / 2) * (Real.log (X ^ (1 / (α * u))) * (dickmanRho u * c₀ ^ (-u))) :=
          mul_le_mul_of_nonneg_left hprod_ge (by positivity)
      _ ≤ (c / 2) * ((X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX_div
            (mul_nonneg (dickmanRho_nonneg u) (Real.rpow_nonneg (by linarith) _))) (by positivity)
      _ = (c / 2) * (X / Real.log (X ^ (1 / (α * u)))) * (dickmanRho u * c₀ ^ (-u)) := by ring
  have hcard : (semiSmoothCount X (X ^ (1 / u)) (X ^ (1 / (α * u))) : ℝ) - 1 ≤
      (((semiSmoothUpTo X (X ^ (1 / u)) (X ^ (1 / (α * u)))).erase 1).card : ℝ) := by
    have h1_pos : 1 ≤ (semiSmoothUpTo X (X ^ (1 / u)) (X ^ (1 / (α * u)))).card :=
      Finset.one_le_card.mpr ⟨1, one_mem_semiSmoothUpTo hX1 _ _⟩
    have hc_r : (((semiSmoothUpTo X (X ^ (1 / u)) (X ^ (1 / (α * u)))).card - 1 : ℕ) : ℝ) ≤
        (((semiSmoothUpTo X (X ^ (1 / u)) (X ^ (1 / (α * u)))).erase 1).card : ℝ) := by
      exact_mod_cast Finset.pred_card_le_card_erase
    rwa [Nat.cast_sub h1_pos, Nat.cast_one, ← semiSmoothCount_def] at hc_r
  linarith

end Nat

end SemiSmoothAsymptotics
