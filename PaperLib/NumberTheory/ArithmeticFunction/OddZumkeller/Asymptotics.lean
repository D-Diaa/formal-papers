module

public import PaperLib.NumberTheory.ArithmeticFunction.Zumkeller
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.NumberTheory.EulerProduct.PositiveMertensProduct
import Mathlib.NumberTheory.Bertrand

/-!
# Odd Zumkeller Consecutive Prime Products: Cutoff Asymptotics and Totient Bounds

Foundational definitions, Meissel–Mertens cutoff asymptotics, and strict Euler totient lower
bounds for odd squarefree consecutive prime products $C_k = p_k p_{k+1} \cdots p_{f(k)+1}$.

## Main declarations

- `Nat.oddZumkellerProd`, `Nat.oddZumkellerProd_def`, `Nat.oddZumkellerProd_pos`,
  `Nat.oddZumkellerProd_odd`, `Nat.squarefree_oddZumkellerProd`,
  `Nat.consecPrimeProd_succ_top`, `Nat.sigma_one_consecPrimeProd_succ_top`,
  `Nat.primeFactors_consecPrimeProd`,
  `Nat.two_mul_consecPrimeProd_le_sigma_sub_two_mul_oddZumkellerProd`,
  `Nat.two_mul_le_sigma_one_oddZumkellerProd`,
  `Nat.even_sigma_one_oddZumkellerProd`,
  `Nat.excess_bounds_oddZumkellerProd`:
  basic arithmetic and divisor-excess properties of $C_k = p_k \cdots p_{f(k)+1}$.
- `Nat.abs_sum_inv_primes_zumkellerEndIndex_sub_log_two_le`,
  `Nat.exists_nth_prime_zumkellerEndIndex_bounds`,
  `Nat.exists_abs_log_nth_prime_zumkellerEndIndex_sub_two_mul_log_le`:
  quantitative Meissel–Mertens asymptotics of $\sum_{j=k}^{f(k)} p_j^{-1}$, $\log p_{f(k)}$,
  $p_{f(k)}$, and $p_{f(k)+1}$.
- `Nat.three_div_two_pi_sq_lt_totient_div_consecPrimeProd`,
  `Nat.three_div_two_pi_sq_lt_totient_div_oddZumkellerProd`:
  strict lower bound $\varphi(n) / n > 3 / (2 \pi^2)$ for $A_k$ and $C_k$ for all $k \ge 1$.
-/

@[expose] public section

namespace Nat

open Finset
open scoped ArithmeticFunction.sigma

/-! ### Basic Properties of `oddZumkellerProd` -/

section OddZumkellerBasic

/-- The consecutive prime product with one extra prime beyond the abundancy cutoff:
`C_k = p_k * p_{k+1} * ... * p_{f(k)+1}`, where `f(k) = zumkellerEndIndex k`. -/
noncomputable def oddZumkellerProd (k : ℕ) : ℕ :=
  consecPrimeProd k (zumkellerEndIndex k + 1)

theorem oddZumkellerProd_def (k : ℕ) :
    oddZumkellerProd k = consecPrimeProd k (zumkellerEndIndex k + 1) := rfl

/-- Every `oddZumkellerProd k` is positive. -/
theorem oddZumkellerProd_pos (k : ℕ) : 0 < oddZumkellerProd k :=
  consecPrimeProd_pos k (zumkellerEndIndex k + 1)

/-- For `1 ≤ k`, `oddZumkellerProd k` is odd. -/
theorem oddZumkellerProd_odd {k : ℕ} (hk : 1 ≤ k) : Odd (oddZumkellerProd k) :=
  consecPrimeProd_odd hk (zumkellerEndIndex k + 1)

/-- Every `oddZumkellerProd k` is squarefree. -/
theorem squarefree_oddZumkellerProd (k : ℕ) : Squarefree (oddZumkellerProd k) :=
  squarefree_consecPrimeProd k (zumkellerEndIndex k + 1)

private theorem strictMono_nth_prime : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Splitting off the top prime from `consecPrimeProd k (m + 1)`. -/
theorem consecPrimeProd_succ_top {k m : ℕ} (hkm : k ≤ m + 1) :
    consecPrimeProd k (m + 1) = consecPrimeProd k m * Nat.nth Nat.Prime (m + 1) := by
  rw [consecPrimeProd_def, consecPrimeProd_def, Finset.prod_Icc_succ_top hkm]

/-- Splitting off the top prime factor from `σ 1 (consecPrimeProd k (m + 1))`. -/
theorem sigma_one_consecPrimeProd_succ_top {k m : ℕ} (hkm : k ≤ m + 1) :
    σ 1 (consecPrimeProd k (m + 1)) =
      σ 1 (consecPrimeProd k m) * (Nat.nth Nat.Prime (m + 1) + 1) := by
  rw [sigma_one_consecPrimeProd, sigma_one_consecPrimeProd, Finset.prod_Icc_succ_top hkm]

/-- The prime factors of `consecPrimeProd k m` are precisely the primes `p_j` for `j ∈ Icc k m`. -/
theorem primeFactors_consecPrimeProd (k m : ℕ) :
    (consecPrimeProd k m).primeFactors = (Icc k m).image (Nat.nth Nat.Prime) := by
  have heq : consecPrimeProd k m = ∏ p ∈ (Icc k m).image (Nat.nth Nat.Prime), p := by
    rw [consecPrimeProd_def,
      Finset.prod_image (fun _ _ _ _ h ↦ strictMono_nth_prime.injective h)]
  rw [heq]
  exact Nat.primeFactors_prod fun p hp ↦ by
    rcases mem_image.mp hp with ⟨j, _, rfl⟩; exact Nat.prime_nth_prime j

/-- The extra prime factor guarantees excess at least `2 * consecPrimeProd k (zumkellerEndIndex k)`:
`2 * A_k ≤ σ 1 C_k - 2 * C_k`. -/
theorem two_mul_consecPrimeProd_le_sigma_sub_two_mul_oddZumkellerProd (k : ℕ) :
    2 * consecPrimeProd k (zumkellerEndIndex k) ≤
      σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k := by
  let f := zumkellerEndIndex k
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hAb := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  have hC : oddZumkellerProd k = consecPrimeProd k f * Nat.nth Nat.Prime (f + 1) :=
    consecPrimeProd_succ_top (by omega)
  have hσC : σ 1 (oddZumkellerProd k) =
      σ 1 (consecPrimeProd k f) * (Nat.nth Nat.Prime (f + 1) + 1) :=
    sigma_one_consecPrimeProd_succ_top (by omega)
  have hmul : 2 * consecPrimeProd k f * (Nat.nth Nat.Prime (f + 1) + 1) ≤
      σ 1 (consecPrimeProd k f) * (Nat.nth Nat.Prime (f + 1) + 1) :=
    Nat.mul_le_mul_right _ hAb
  rw [hσC, hC]
  refine Nat.le_sub_of_add_le ?_
  calc 2 * consecPrimeProd k f + 2 * (consecPrimeProd k f * Nat.nth Nat.Prime (f + 1))
      = 2 * consecPrimeProd k f * (Nat.nth Nat.Prime (f + 1) + 1) := by ring
    _ ≤ σ 1 (consecPrimeProd k f) * (Nat.nth Nat.Prime (f + 1) + 1) := hmul

/-- Every `oddZumkellerProd k` is abundant: `2 * C_k ≤ σ 1 C_k`. -/
theorem two_mul_le_sigma_one_oddZumkellerProd (k : ℕ) :
    2 * oddZumkellerProd k ≤ σ 1 (oddZumkellerProd k) := by
  let f := zumkellerEndIndex k
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hAb := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  have hC : oddZumkellerProd k = consecPrimeProd k f * Nat.nth Nat.Prime (f + 1) :=
    consecPrimeProd_succ_top (by omega)
  have hσC : σ 1 (oddZumkellerProd k) =
      σ 1 (consecPrimeProd k f) * (Nat.nth Nat.Prime (f + 1) + 1) :=
    sigma_one_consecPrimeProd_succ_top (by omega)
  rw [hσC, hC]
  calc 2 * (consecPrimeProd k f * Nat.nth Nat.Prime (f + 1))
      = (2 * consecPrimeProd k f) * Nat.nth Nat.Prime (f + 1) := by ring
    _ ≤ σ 1 (consecPrimeProd k f) * Nat.nth Nat.Prime (f + 1) := Nat.mul_le_mul_right _ hAb
    _ ≤ σ 1 (consecPrimeProd k f) * (Nat.nth Nat.Prime (f + 1) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- Bertrand's postulate in `Nat.nth Nat.Prime` form: `p_{n+1} ≤ 2 * p_n`. -/
theorem nth_prime_succ_le_two_mul (n : ℕ) :
    Nat.nth Nat.Prime (n + 1) ≤ 2 * Nat.nth Nat.Prime n := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime n) (Nat.prime_nth_prime n).ne_zero
  have hcount : n + 1 ≤ Nat.count Nat.Prime q := by
    by_contra hlt_c; push Not at hlt_c
    have : q ≤ Nat.nth Nat.Prime n :=
      (Nat.nth_count hq).symm ▸ strictMono_nth_prime.monotone (by omega)
    omega
  exact (strictMono_nth_prime.monotone hcount).trans ((Nat.nth_count hq).le.trans hle)

/-- For `2 ≤ k`, the `k`-th prime satisfies `5 ≤ p_k`. -/
theorem nth_prime_ge_five {k : ℕ} (hk : 2 ≤ k) : 5 ≤ Nat.nth Nat.Prime k := by
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    have hlt : 3 < Nat.nth Nat.Prime 2 :=
      Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime (by omega)
    have hle : Nat.nth Nat.Prime 2 ≤ 5 := by
      have hc : 2 ≤ Nat.count Nat.Prime 5 := by decide
      exact (strictMono_nth_prime.monotone hc).trans (Nat.nth_count (by decide)).le
    have hne4 : Nat.nth Nat.Prime 2 ≠ 4 := fun h ↦ absurd (h ▸ Nat.prime_nth_prime 2) (by decide)
    omega
  exact h2 ▸ strictMono_nth_prime.monotone hk

/-- For `1 ≤ k`, the minimal abundancy cutoff strictly exceeds `k`: `k < zumkellerEndIndex k`. -/
theorem lt_zumkellerEndIndex {k : ℕ} (hk : 1 ≤ k) : k < zumkellerEndIndex k := by
  have hkf : k ≤ zumkellerEndIndex k := le_zumkellerEndIndex k
  refine lt_of_le_of_ne hkf fun heq ↦ ?_
  have hAb := two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  rw [← heq, sigma_one_consecPrimeProd, consecPrimeProd_def, Icc_self, prod_singleton,
    prod_singleton] at hAb
  have hp3 : 3 ≤ Nat.nth Nat.Prime k :=
    Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime.monotone hk
  omega

/-- For `1 ≤ k`, the divisor sum `σ 1 (oddZumkellerProd k)` is even. -/
theorem even_sigma_one_oddZumkellerProd {k : ℕ} (hk : 1 ≤ k) :
    Even (σ 1 (oddZumkellerProd k)) := by
  rw [oddZumkellerProd_def, sigma_one_consecPrimeProd]
  have hmem : k ∈ Icc k (zumkellerEndIndex k + 1) :=
    mem_Icc.mpr ⟨le_rfl, (le_zumkellerEndIndex k).trans (Nat.le_succ _)⟩
  rw [← mul_prod_erase _ _ hmem]
  have hgt : 2 < Nat.nth Nat.Prime k :=
    Nat.nth_prime_zero_eq_two ▸ strictMono_nth_prime (by omega)
  rcases (Nat.prime_nth_prime k).odd_of_ne_two (by omega) with ⟨r, hr⟩
  exact ⟨(r + 1) * ∏ j ∈ (Icc k (zumkellerEndIndex k + 1)).erase k, (Nat.nth Nat.Prime j + 1),
    by rw [hr]; ring⟩

/-- For `1 ≤ k`, the half-excess `E = (σ 1 C_k - 2 * C_k) / 2` satisfies `A_k ≤ E ≤ 4 * A_k` and
`2 * E = σ 1 C_k - 2 * C_k`. -/
theorem excess_bounds_oddZumkellerProd {k : ℕ} (hk : 1 ≤ k) :
    let A := consecPrimeProd k (zumkellerEndIndex k)
    let E := (σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k) / 2
    A ≤ E ∧ E ≤ 4 * A ∧ 2 * E = σ 1 (oddZumkellerProd k) - 2 * oddZumkellerProd k := by
  set f := zumkellerEndIndex k
  set A := consecPrimeProd k f
  set C := oddZumkellerProd k
  set E := (σ 1 C - 2 * C) / 2
  have hkf_lt : k < f := lt_zumkellerEndIndex hk
  have hAbC : 2 * C ≤ σ 1 C := two_mul_le_sigma_one_oddZumkellerProd k
  have h2E : 2 * E = σ 1 C - 2 * C := by
    rcases even_sigma_one_oddZumkellerProd hk with ⟨t, ht⟩
    change σ 1 C = t + t at ht
    omega
  have hlo : A ≤ E := by
    have h2A : 2 * A ≤ σ 1 C - 2 * C :=
      two_mul_consecPrimeProd_le_sigma_sub_two_mul_oddZumkellerProd k
    omega
  set B := consecPrimeProd k (f - 1)
  have hsucc : f - 1 + 1 = f := by omega
  have hA_eq : A = B * Nat.nth Nat.Prime f := by
    simpa [hsucc] using consecPrimeProd_succ_top (k := k) (m := f - 1) (by omega)
  have hσA_le : σ 1 A ≤ 2 * A + 2 * B := by
    have hσA_eq : σ 1 A = σ 1 B * (Nat.nth Nat.Prime f + 1) := by
      simpa [B, hsucc] using sigma_one_consecPrimeProd_succ_top (k := k) (m := f - 1) (by omega)
    have hlt := sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex (k := k) (m := f - 1)
      (by omega) (by omega)
    have h1 := Nat.mul_le_mul_right (Nat.nth Nat.Prime f + 1) hlt.le
    rw [hσA_eq, hA_eq]; linarith
  have hC : C = A * Nat.nth Nat.Prime (f + 1) := consecPrimeProd_succ_top (by omega)
  have hσC : σ 1 C = σ 1 A * (Nat.nth Nat.Prime (f + 1) + 1) :=
    sigma_one_consecPrimeProd_succ_top (by omega)
  have hpf1 : Nat.nth Nat.Prime (f + 1) ≤ 2 * Nat.nth Nat.Prime f := nth_prime_succ_le_two_mul f
  have hpf : 3 ≤ Nat.nth Nat.Prime f :=
    Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime.monotone (by omega)
  have hB_le : B * Nat.nth Nat.Prime (f + 1) ≤ 2 * A := by rw [hA_eq]; nlinarith
  have hB_le_A : B ≤ A := by rw [hA_eq]; nlinarith
  have hmul := Nat.mul_le_mul_right (Nat.nth Nat.Prime (f + 1) + 1) hσA_le
  have hσC_le : σ 1 C ≤ 2 * C + 8 * A := by nlinarith [hC, hσC]
  exact ⟨hlo, by omega, h2E⟩

end OddZumkellerBasic

/-! ### Asymptotic Bounds on `zumkellerEndIndex` via Meissel–Mertens -/

section ZumkellerEndIndexBounds

private theorem sum_inv_Icc_nth_prime_eq (k m : ℕ) (hkm : k ≤ m) :
    (∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ))) =
      EulerProduct.mertensSecondSum (Nat.nth Nat.Prime m : ℝ) -
        EulerProduct.mertensSecondSum (Nat.nth Nat.Prime k : ℝ) +
        1 / (Nat.nth Nat.Prime k : ℝ) := by
  have himg : ∀ n : ℕ,
      (Icc 0 n).image (Nat.nth Nat.Prime) = Nat.primesLE (Nat.nth Nat.Prime n) := fun n ↦ by
    ext p; simp only [mem_image, mem_Icc, zero_le, true_and, Nat.mem_primesLE]
    refine ⟨fun ⟨j, hj, heq⟩ ↦
        ⟨heq ▸ strictMono_nth_prime.monotone hj, heq ▸ Nat.prime_nth_prime j⟩,
      fun ⟨hp_le, hp⟩ ↦ ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩⟩
    by_contra hgt; push Not at hgt
    have := strictMono_nth_prime hgt; rw [Nat.nth_count hp] at this; omega
  have hms : ∀ n : ℕ, EulerProduct.mertensSecondSum (Nat.nth Nat.Prime n : ℝ) =
      ∑ j ∈ Icc 0 n, (1 / (Nat.nth Nat.Prime j : ℝ)) := fun n ↦ by
    rw [EulerProduct.mertensSecondSum_eq, Nat.floor_natCast, ← himg n,
      sum_image fun _ _ _ _ h ↦ strictMono_nth_prime.injective h]
  rw [hms m, hms k]
  have h1 : Icc 0 m = Icc 0 k ∪ Icc (k + 1) m := by ext j; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 0 k) (Icc (k + 1) m) :=
    disjoint_left.mpr fun j hj₁ hj₂ ↦ by rw [mem_Icc] at hj₁ hj₂; omega
  have h2 : Icc k m = insert k (Icc (k + 1) m) := by ext j; simp only [mem_insert, mem_Icc]; omega
  rw [h1, sum_union hdisj, h2, sum_insert (by simp)]; ring

private theorem sigma_div_consecPrimeProd_eq_prod (k m : ℕ) :
    (σ 1 (consecPrimeProd k m) : ℝ) / (consecPrimeProd k m : ℝ) =
      ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) := by
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (consecPrimeProd_pos k m).ne'),
    sigma_one_consecPrimeProd, consecPrimeProd_def]
  push_cast; rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have hp_ne : (Nat.nth Nat.Prime j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_nth_prime j).ne_zero
  field_simp [hp_ne]

private theorem log_prod_one_add_inv_le (s : Finset ℕ) :
    Real.log (∏ j ∈ s, (1 + 1 / (Nat.nth Nat.Prime j : ℝ))) ≤
      ∑ j ∈ s, (1 / (Nat.nth Nat.Prime j : ℝ)) := by
  have hpos : ∀ j ∈ s, 0 < 1 + 1 / (Nat.nth Nat.Prime j : ℝ) := fun j _ ↦ by
    have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
    positivity
  rw [Real.log_prod fun j hj ↦ (hpos j hj).ne']
  exact sum_le_sum fun j hj ↦ by linarith [Real.log_le_sub_one_of_pos (hpos j hj)]

private theorem sum_inv_zumkellerEndIndex_ge_log_two (k : ℕ) :
    Real.log 2 ≤ ∑ j ∈ Icc k (zumkellerEndIndex k), (1 / (Nat.nth Nat.Prime j : ℝ)) := by
  set f := zumkellerEndIndex k
  have hAb : (2 : ℝ) ≤ ∏ j ∈ Icc k f, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) := by
    rw [← sigma_div_consecPrimeProd_eq_prod,
      le_div_iff₀ (Nat.cast_pos.mpr (consecPrimeProd_pos k f))]
    exact_mod_cast two_mul_le_sigma_one_consecPrimeProd_zumkellerEndIndex k
  exact (Real.log_le_log (by norm_num) hAb).trans (log_prod_one_add_inv_le _)

/-- The reciprocal sum over prime factors of `oddZumkellerProd k` is at least `log 2`. -/
theorem sum_inv_primeFactors_oddZumkellerProd_ge_log_two (k : ℕ) :
    Real.log 2 ≤ ∑ p ∈ (oddZumkellerProd k).primeFactors, (1 / (p : ℝ)) := by
  set f := zumkellerEndIndex k
  have hsub : (Icc k f).image (Nat.nth Nat.Prime) ⊆ (oddZumkellerProd k).primeFactors := by
    rw [oddZumkellerProd_def, primeFactors_consecPrimeProd]
    exact image_subset_image fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega
  have h2 : ∑ j ∈ Icc k f, (1 / (Nat.nth Nat.Prime j : ℝ)) =
      ∑ p ∈ (Icc k f).image (Nat.nth Nat.Prime), (1 / (p : ℝ)) :=
    (sum_image (f := fun p : ℕ ↦ 1 / (p : ℝ))
      fun _ _ _ _ h ↦ strictMono_nth_prime.injective h).symm
  exact (sum_inv_zumkellerEndIndex_ge_log_two k).trans
    (h2 ▸ sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)

private theorem sum_inv_sub_le_log_prod_one_add_inv (s : Finset ℕ) :
    (∑ j ∈ s, (1 / (Nat.nth Nat.Prime j : ℝ))) -
        ∑ j ∈ s, (1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) ≤
      Real.log (∏ j ∈ s, (1 + 1 / (Nat.nth Nat.Prime j : ℝ))) := by
  have hpos : ∀ j ∈ s, 1 + 1 / (Nat.nth Nat.Prime j : ℝ) ≠ 0 := fun j _ ↦ by
    have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
    positivity
  rw [Real.log_prod hpos, ← sum_sub_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  set u : ℝ := 1 / (Nat.nth Nat.Prime j : ℝ)
  have hu0 : 0 < u := by
    have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
    positivity
  have h1 : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + u)⁻¹)
    rw [Real.log_inv] at h; linarith
  have h2 : u - u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
    have hsub : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp; ring
    rw [hsub, le_div_iff₀ (by linarith : 0 < 1 + u)]; nlinarith [sq_nonneg u]
  have hsq : u ^ 2 = 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2 := by simp only [u, div_pow, one_pow]
  linarith

private theorem sum_inv_sq_Icc_le_two_div {k m : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) ≤ 2 / (Nat.nth Nat.Prime k : ℝ) := by
  by_cases hkm : k ≤ m
  · set P := Nat.nth Nat.Prime k
    have hP3 : 3 ≤ P := Nat.nth_prime_one_eq_three ▸ strictMono_nth_prime.monotone hk
    have hP_pos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    let S := (Icc k m).image (Nat.nth Nat.Prime)
    have himg : ∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) =
        ∑ n ∈ S, (1 / (n : ℝ) ^ 2) :=
      (sum_image (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
        fun _ _ _ _ h ↦ strictMono_nth_prime.injective h).symm
    set N := Nat.nth Nat.Prime m
    have hPN : P ≤ N := strictMono_nth_prime.monotone hkm
    have hsub : S ⊆ Icc P N := fun n hn ↦ by
      rcases mem_image.mp hn with ⟨j, hj, rfl⟩
      exact mem_Icc.mpr ⟨strictMono_nth_prime.monotone (mem_Icc.mp hj).1,
        strictMono_nth_prime.monotone (mem_Icc.mp hj).2⟩
    have hle_Icc : ∑ n ∈ S, (1 / (n : ℝ) ^ 2) ≤ ∑ n ∈ Icc P N, (1 / (n : ℝ) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have htel : ∀ r : ℕ, P ≤ r →
        ∑ n ∈ Icc P r, (1 / (n : ℝ) ^ 2) ≤ 1 / ((P : ℝ) - 1) - 1 / (r : ℝ) := fun r hr ↦ by
      induction r, hr using Nat.le_induction with
      | base =>
        rw [Icc_self, sum_singleton]
        have hP3R : (3 : ℝ) ≤ P := by exact_mod_cast hP3
        have hP1_ne : (P : ℝ) - 1 ≠ 0 := by linarith
        rw [show 1 / ((P : ℝ) - 1) - 1 / (P : ℝ) = 1 / (((P : ℝ) - 1) * (P : ℝ)) by
          field_simp [hP1_ne, hP_pos.ne']; ring]
        exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      | succ r hr ih =>
        rw [Finset.sum_Icc_succ_top (by omega : P ≤ r + 1)]
        have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le hP_pos (Nat.cast_le.mpr hr)
        have hstep : 1 / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          push_cast
          rw [show 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) by
            field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have h1 := htel N hPN
    have hP_bound : 1 / ((P : ℝ) - 1) ≤ 2 / (P : ℝ) := by
      have hP3R : (3 : ℝ) ≤ P := by exact_mod_cast hP3
      rw [div_le_div_iff₀ (by linarith) hP_pos]; linarith
    linarith [show 0 ≤ 1 / (N : ℝ) by positivity]
  · rw [Icc_eq_empty hkm, sum_empty]; positivity

/-- For every `1 ≤ k`, the prime reciprocal sum from `k` to `zumkellerEndIndex k` approximates
`log 2` within `3 / p_k`:
`|(∑_{j=k}^{f(k)} 1 / p_j) - log 2| ≤ 3 / p_k`. -/
theorem abs_sum_inv_primes_zumkellerEndIndex_sub_log_two_le {k : ℕ} (hk : 1 ≤ k) :
    |(∑ j ∈ Icc k (zumkellerEndIndex k), (1 / (Nat.nth Nat.Prime j : ℝ))) - Real.log 2| ≤
      3 / (Nat.nth Nat.Prime k : ℝ) := by
  set f := zumkellerEndIndex k
  set P : ℝ := (Nat.nth Nat.Prime k : ℝ)
  have hkf_lt : k < f := lt_zumkellerEndIndex hk
  set m := f - 1
  have hkm : k ≤ m := by omega
  have hmf : m < f := by omega
  have hsucc : m + 1 = f := by omega
  have hlo : Real.log 2 ≤ ∑ j ∈ Icc k f, (1 / (Nat.nth Nat.Prime j : ℝ)) :=
    sum_inv_zumkellerEndIndex_ge_log_two k
  have hdef : ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) < 2 := by
    rw [← sigma_div_consecPrimeProd_eq_prod,
      div_lt_iff₀ (Nat.cast_pos.mpr (consecPrimeProd_pos k m))]
    exact_mod_cast sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex hkm hmf
  have hprod_pos : 0 < ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
    prod_pos fun j _ ↦ by
      have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
      positivity
  have hlog_lt := Real.log_lt_log hprod_pos hdef
  have hsum_m : ∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ)) ≤ Real.log 2 + 2 / P := by
    linarith [sum_inv_sub_le_log_prod_one_add_inv (Icc k m),
      sum_inv_sq_Icc_le_two_div (m := m) hk]
  have hPf_ge : P ≤ (Nat.nth Nat.Prime f : ℝ) :=
    Nat.cast_le.mpr (strictMono_nth_prime.monotone hkf_lt.le)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hlast_le : 1 / (Nat.nth Nat.Prime f : ℝ) ≤ 1 / P :=
    one_div_le_one_div_of_le hP_pos hPf_ge
  have hsplit : ∑ j ∈ Icc k f, (1 / (Nat.nth Nat.Prime j : ℝ)) =
      (∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ))) + 1 / (Nat.nth Nat.Prime f : ℝ) := by
    rw [← hsucc, Finset.sum_Icc_succ_top (by omega : k ≤ m + 1)]
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ 3 / P by positivity]
  · linarith [show 2 / P + 1 / P = 3 / P by ring]

private theorem sum_inv_sq_Icc_le_inv_log {k m : ℕ}
    (hk : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ)) :
    ∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) ≤
      1 / Real.log (Nat.nth Nat.Prime k : ℝ) := by
  set P : ℝ := (Nat.nth Nat.Prime k : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hP_ge_100 : (100 : ℝ) ≤ P := by linarith [Real.add_one_le_exp (100 : ℝ)]
  have hlogP_pos : 0 < Real.log P := Real.log_pos (by linarith)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have : P = 2 := by simp [P, nth_prime_zero_eq_two]
    linarith
  have hlogP_le : 2 * Real.log P ≤ P := by
    have h := Real.pow_div_factorial_le_exp (Real.log P) hlogP_pos.le 2
    norm_num [Nat.factorial] at h
    rw [Real.exp_log hP_pos] at h
    have hlog_ge : (100 : ℝ) ≤ Real.log P := by
      rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hk
    nlinarith
  refine (sum_inv_sq_Icc_le_two_div (m := m) hk1).trans ?_
  rw [div_le_div_iff₀ hP_pos hlogP_pos]
  linarith

private theorem log_nth_prime_zumkellerEndIndex_lower {k : ℕ}
    (hk : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ)) :
    2 * Real.log (Nat.nth Nat.Prime k : ℝ) - 62 ≤
      Real.log (Nat.nth Nat.Prime (zumkellerEndIndex k) : ℝ) := by
  set f := zumkellerEndIndex k
  set P : ℝ := (Nat.nth Nat.Prime k : ℝ)
  set Pf : ℝ := (Nat.nth Nat.Prime f : ℝ)
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hP_pos : 0 < P := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hPf_pos : 0 < Pf := Nat.cast_pos.mpr (Nat.prime_nth_prime f).pos
  have hP_le_Pf : P ≤ Pf := Nat.cast_le.mpr (strictMono_nth_prime.monotone hkf)
  have hP_ge_2 : (2 : ℝ) ≤ P := by
    simpa [P] using (Nat.cast_le (α := ℝ)).mpr (Nat.prime_nth_prime k).two_le
  have hlogP_ge : (100 : ℝ) ≤ Real.log P := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hk
  have hlogP_pos : 0 < Real.log P := by linarith
  have hlogPf_pos : 0 < Real.log Pf := by linarith [Real.log_le_log hP_pos hP_le_Pf]
  have hMM_P :=
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hP_ge_2
  have hMM_Pf :=
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
      (hP_ge_2.trans hP_le_Pf)
  have hlog_ge := sum_inv_zumkellerEndIndex_ge_log_two k
  have hsum_eq := sum_inv_Icc_nth_prime_eq k f hkf
  have hinv_P_le : 1 / P ≤ 1 / Real.log P :=
    one_div_le_one_div_of_le hlogP_pos (by linarith [Real.log_le_sub_one_of_pos hP_pos])
  have hloglog_lo : Real.log (Real.log P) + Real.log 2 - 31 / Real.log P ≤
      Real.log (Real.log Pf) := by
    have h1 := (abs_le.mp hMM_P).1; have h2 := (abs_le.mp hMM_Pf).2
    have h3 : 15 / Real.log Pf ≤ 15 / Real.log P :=
      div_le_div_of_nonneg_left (by norm_num) hlogP_pos (Real.log_le_log hP_pos hP_le_Pf)
    have h4 : 31 / Real.log P = 15 / Real.log P + 15 / Real.log P + 1 / Real.log P := by ring
    linarith
  have hexp := Real.exp_le_exp.mpr hloglog_lo
  rw [Real.exp_log hlogPf_pos, Real.exp_sub, Real.exp_add, Real.exp_log hlogP_pos,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
  have h1 : 1 - 31 / Real.log P ≤ (Real.exp (31 / Real.log P))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(31 / Real.log P))]
  have h2 : Real.log P * 2 * (1 - 31 / Real.log P) ≤
      Real.log P * 2 / Real.exp (31 / Real.log P) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : Real.log P * 2 * (1 - 31 / Real.log P) = 2 * Real.log P - 62 := by
    field_simp [hlogP_pos.ne']; ring
  linarith

private theorem log_nth_prime_zumkellerEndIndex_upper {k : ℕ}
    (hk : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ)) :
    Real.log (Nat.nth Nat.Prime (zumkellerEndIndex k) : ℝ) ≤
      2 * Real.log (Nat.nth Nat.Prime k : ℝ) + 132 := by
  set f := zumkellerEndIndex k
  set P : ℝ := (Nat.nth Nat.Prime k : ℝ)
  set Pf : ℝ := (Nat.nth Nat.Prime f : ℝ)
  have hkf : k ≤ f := le_zumkellerEndIndex k
  have hP_pos : 0 < P := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hPf_pos : 0 < Pf := Nat.cast_pos.mpr (Nat.prime_nth_prime f).pos
  have hP_ge_2 : (2 : ℝ) ≤ P := by
    simpa [P] using (Nat.cast_le (α := ℝ)).mpr (Nat.prime_nth_prime k).two_le
  have hlogP_ge : (100 : ℝ) ≤ Real.log P := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hk
  have hlogP_pos : 0 < Real.log P := by linarith
  have hlog2_hi : Real.log 2 ≤ (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  by_cases hkf_eq : k = f
  · have : Pf = P := by simp only [Pf, P, hkf_eq]
    rw [this]; linarith
  · set m := f - 1
    have hkm : k ≤ m := by omega
    have hmf : m < f := by omega
    have hsucc : m + 1 = f := by omega
    set Pm : ℝ := (Nat.nth Nat.Prime m : ℝ)
    have hPm_pos : 0 < Pm := Nat.cast_pos.mpr (Nat.prime_nth_prime m).pos
    have hP_le_Pm : P ≤ Pm := Nat.cast_le.mpr (strictMono_nth_prime.monotone hkm)
    have hlogPm_pos : 0 < Real.log Pm :=
      lt_of_lt_of_le hlogP_pos (Real.log_le_log hP_pos hP_le_Pm)
    have hdef : ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) < 2 := by
      rw [← sigma_div_consecPrimeProd_eq_prod,
        div_lt_iff₀ (Nat.cast_pos.mpr (consecPrimeProd_pos k m))]
      exact_mod_cast sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex hkm hmf
    have hprod_pos : 0 < ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
      prod_pos fun j _ ↦ by
        have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
        positivity
    have hlog_lt := Real.log_lt_log hprod_pos hdef
    have hsum_m_lt : ∑ j ∈ Icc k m, (1 / (Nat.nth Nat.Prime j : ℝ)) ≤
        Real.log 2 + 1 / Real.log P := by
      linarith [sum_inv_sub_le_log_prod_one_add_inv (Icc k m),
        sum_inv_sq_Icc_le_inv_log (m := m) hk]
    have hsum_m_eq := sum_inv_Icc_nth_prime_eq k m hkm
    have hMM_P :=
      EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hP_ge_2
    have hMM_Pm :=
      EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (hP_ge_2.trans hP_le_Pm)
    have h15Pm : 15 / Real.log Pm ≤ 15 / Real.log P :=
      div_le_div_of_nonneg_left (by norm_num) hlogP_pos (Real.log_le_log hP_pos hP_le_Pm)
    have hloglog_hi : Real.log (Real.log Pm) ≤
        Real.log (Real.log P) + Real.log 2 + 31 / Real.log P := by
      have h1 := (abs_le.mp hMM_Pm).1; have h2 := (abs_le.mp hMM_P).2
      have hinv_pos : 0 ≤ 1 / P := by positivity
      have h4 : 31 / Real.log P = 15 / Real.log P + 15 / Real.log P + 1 / Real.log P := by ring
      linarith
    have hlogPm_hi : Real.log Pm ≤ 2 * Real.log P + 131 := by
      have hexp := Real.exp_le_exp.mpr hloglog_hi
      rw [Real.exp_log hlogPm_pos, Real.exp_add, Real.exp_add, Real.exp_log hlogP_pos,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      set u : ℝ := 31 / Real.log P
      have hu0 : 0 ≤ u := by positivity
      have hu_le : u ≤ 31 / 100 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogP_ge
      have hexp_u : Real.exp u ≤ 1 + 2 * u := by
        have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        have hpos1 : 0 < 1 - u := by linarith
        have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
          rw [← inv_inv (Real.exp u), ← Real.exp_neg]; exact inv_anti₀ hpos1 h1
        exact h2.trans ((inv_le_iff_one_le_mul₀' hpos1).mpr (by nlinarith))
      have hmul := mul_le_mul_of_nonneg_left hexp_u (by positivity : 0 ≤ Real.log P * 2)
      have hsimp : Real.log P * 2 * (1 + 2 * u) = 2 * Real.log P + 124 := by
        simp only [u]; field_simp [hlogP_pos.ne']; ring
      linarith
    have hPf_le_2Pm : Pf ≤ 2 * Pm := by
      have h := nth_prime_succ_le_two_mul m; rw [hsucc] at h
      simpa [Pf, Pm] using (Nat.cast_le (α := ℝ)).mpr h
    have hlogPf_le : Real.log Pf ≤ Real.log Pm + Real.log 2 := by
      calc Real.log Pf ≤ Real.log (2 * Pm) := Real.log_le_log hPf_pos hPf_le_2Pm
        _ = Real.log Pm + Real.log 2 := by rw [Real.log_mul (by norm_num) hPm_pos.ne', add_comm]
    linarith

/-- For all sufficiently large `k` (explicitly whenever `exp 100 ≤ p_k`), `log p_{f(k)}` equals
`2 * log p_k + O(1)`: `|log p_{f(k)} - 2 * log p_k| ≤ 132`. -/
theorem exists_abs_log_nth_prime_zumkellerEndIndex_sub_two_mul_log_le :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      |Real.log (Nat.nth Nat.Prime (zumkellerEndIndex k) : ℝ) -
        2 * Real.log (Nat.nth Nat.Prime k : ℝ)| ≤ 132 := by
  refine ⟨Nat.ceil (Real.exp 100), fun k hk ↦ ?_⟩
  have hPk : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk.trans (strictMono_nth_prime.id_le k)))
  rw [abs_le]
  exact ⟨by linarith [log_nth_prime_zumkellerEndIndex_lower hPk],
    by linarith [log_nth_prime_zumkellerEndIndex_upper hPk]⟩

/-- Quantitative bounds on the cutoff prime `p_{f(k)}` and its successor `p_{f(k)+1}` when
`exp 100 ≤ p_k`: `exp (-132) * p_k ^ 2 ≤ p_{f(k)}`, `p_{f(k)+1} ≤ exp 133 * p_k ^ 2`, and
`log p_{f(k)+1} ≤ 2 * log p_k + 133`. -/
theorem exists_nth_prime_zumkellerEndIndex_bounds {k : ℕ}
    (hk : Real.exp 100 ≤ (Nat.nth Nat.Prime k : ℝ)) :
    Real.exp (-132) * (Nat.nth Nat.Prime k : ℝ) ^ 2 ≤
        (Nat.nth Nat.Prime (zumkellerEndIndex k) : ℝ) ∧
      (Nat.nth Nat.Prime (zumkellerEndIndex k + 1) : ℝ) ≤
        Real.exp 133 * (Nat.nth Nat.Prime k : ℝ) ^ 2 ∧
      Real.log (Nat.nth Nat.Prime (zumkellerEndIndex k + 1) : ℝ) ≤
        2 * Real.log (Nat.nth Nat.Prime k : ℝ) + 133 := by
  set f := zumkellerEndIndex k
  set P : ℝ := (Nat.nth Nat.Prime k : ℝ)
  set Pf : ℝ := (Nat.nth Nat.Prime f : ℝ)
  set Pf1 : ℝ := (Nat.nth Nat.Prime (f + 1) : ℝ)
  have hP_pos : 0 < P := Nat.cast_pos.mpr (Nat.prime_nth_prime k).pos
  have hPf_pos : 0 < Pf := Nat.cast_pos.mpr (Nat.prime_nth_prime f).pos
  have hPf1_pos : 0 < Pf1 := Nat.cast_pos.mpr (Nat.prime_nth_prime (f + 1)).pos
  have hlogPf_lo := log_nth_prime_zumkellerEndIndex_lower hk
  have hlogPf_hi := log_nth_prime_zumkellerEndIndex_upper hk
  have hlog2_hi : Real.log 2 ≤ (70 / 100 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hPf_lo : Real.exp (-132) * P ^ 2 ≤ Pf := by
    have h1 : Real.exp (-132) * P ^ 2 = Real.exp (2 * Real.log P - 132) := by
      rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hP_pos, Real.exp_neg]; ring
    rw [h1, ← Real.exp_log hPf_pos]; exact Real.exp_le_exp.mpr (by linarith)
  have hPf1_le_2Pf : Pf1 ≤ 2 * Pf := by
    simpa [Pf1, Pf] using (Nat.cast_le (α := ℝ)).mpr (nth_prime_succ_le_two_mul f)
  have hlogPf1_hi : Real.log Pf1 ≤ 2 * Real.log P + 133 := by
    have h1 : Real.log Pf1 ≤ Real.log Pf + Real.log 2 := by
      calc Real.log Pf1 ≤ Real.log (2 * Pf) := Real.log_le_log hPf1_pos hPf1_le_2Pf
        _ = Real.log Pf + Real.log 2 := by rw [Real.log_mul (by norm_num) hPf_pos.ne', add_comm]
    linarith
  have hPf1_hi : Pf1 ≤ Real.exp 133 * P ^ 2 := by
    have h1 : Real.exp 133 * P ^ 2 = Real.exp (2 * Real.log P + 133) := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hP_pos]; ring
    rw [h1, ← Real.exp_log hPf1_pos]; exact Real.exp_le_exp.mpr hlogPf1_hi
  exact ⟨hPf_lo, hPf1_hi, hlogPf1_hi⟩

end ZumkellerEndIndexBounds

/-! ### Euler Totient Lower Bounds -/

section TotientLowerBound

private theorem prod_one_sub_inv_sq_gt_six_div_pi_sq {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    6 / Real.pi ^ 2 < ∏ j ∈ Icc k m, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) := by
  let N := Nat.nth Nat.Prime m
  have hbase := EulerProduct.prod_prime_one_sub_inv_sq_sub_nonneg N
  have hsplit : (Icc 1 N).filter Nat.Prime =
      (range k).image (Nat.nth Nat.Prime) ∪ (Icc k m).image (Nat.nth Nat.Prime) := by
    ext p; simp only [mem_filter, mem_Icc, mem_union, mem_image, mem_range]
    constructor
    · rintro ⟨⟨_, hpN⟩, hp⟩
      let j := Nat.count Nat.Prime p
      have hj_eq : Nat.nth Nat.Prime j = p := Nat.nth_count hp
      have hjm : j ≤ m := by
        by_contra hgt; push Not at hgt
        have : N < p := hj_eq ▸ strictMono_nth_prime hgt; omega
      rcases lt_or_ge j k with hjk | hjk
      · exact Or.inl ⟨j, hjk, hj_eq⟩
      · exact Or.inr ⟨j, ⟨hjk, hjm⟩, hj_eq⟩
    · rintro (⟨j, hjk, rfl⟩ | ⟨j, ⟨_, hjm⟩, rfl⟩)
      · exact ⟨⟨(Nat.prime_nth_prime j).one_le,
          strictMono_nth_prime.monotone (by omega)⟩, Nat.prime_nth_prime j⟩
      · exact ⟨⟨(Nat.prime_nth_prime j).one_le,
          strictMono_nth_prime.monotone hjm⟩, Nat.prime_nth_prime j⟩
  have hdisj : Disjoint ((range k).image (Nat.nth Nat.Prime))
      ((Icc k m).image (Nat.nth Nat.Prime)) := by
    rw [disjoint_left]; intro p hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨i, hi, rfl⟩; rcases mem_image.mp hp₂ with ⟨j, hj, hij⟩
    have := strictMono_nth_prime.injective hij
    rw [mem_range] at hi; rw [mem_Icc] at hj; omega
  have hprod_eq : ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2) =
      (∏ j ∈ range k, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2)) *
        (∏ j ∈ Icc k m, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2)) := by
    rw [hsplit, prod_union hdisj,
      prod_image (fun _ _ _ _ h ↦ strictMono_nth_prime.injective h),
      prod_image (fun _ _ _ _ h ↦ strictMono_nth_prime.injective h)]
  have hterm_pos : ∀ j : ℕ, 0 < 1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2 := fun j ↦ by
    have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
      exact_mod_cast (Nat.prime_nth_prime j).two_le
    have h4 : 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2 ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hterm_lt_one : ∀ j : ℕ, 1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2 < 1 := fun j ↦ by
    have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
    linarith [show 0 < 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2 by positivity]
  have hleft_lt_one : ∏ j ∈ range k, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2) < 1 := by
    rw [← mul_prod_erase (range k) _ (mem_range.mpr (by omega : 0 < k))]
    have hrest_le := Finset.prod_le_one₀ (s := (range k).erase 0)
      (fun j _ ↦ (hterm_pos j).le) (fun j _ ↦ (hterm_lt_one j).le)
    have hrest_pos := prod_pos (s := (range k).erase 0) fun j _ ↦ hterm_pos j
    nlinarith [hterm_pos 0, hterm_lt_one 0]
  have hright_pos := prod_pos (s := Icc k m) fun j _ ↦ hterm_pos j
  nlinarith

private theorem totient_div_consecPrimeProd_eq (k m : ℕ) :
    ((consecPrimeProd k m).totient : ℝ) / (consecPrimeProd k m : ℝ) =
      (∏ j ∈ Icc k m, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2)) /
        (∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ))) := by
  have hposP : ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) ≠ 0 :=
    (prod_pos fun j _ ↦ by
      have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
      positivity).ne'
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (consecPrimeProd_pos k m).ne') hposP,
    totient_consecPrimeProd, consecPrimeProd_def]
  push_cast; rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have hp_ne : (Nat.nth Nat.Prime j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_nth_prime j).ne_zero
  rw [Nat.cast_sub (Nat.prime_nth_prime j).one_le, Nat.cast_one]; field_simp [hp_ne]; ring

private theorem prod_one_add_inv_le_of_zumkellerEndIndex {k : ℕ} {c : ℝ}
    (hc : ∀ j, k ≤ j → 1 + 1 / (Nat.nth Nat.Prime j : ℝ) ≤ c) (hc_pos : 0 ≤ c) :
    ∏ j ∈ Icc k (zumkellerEndIndex k), (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) ≤ 2 * c := by
  set f := zumkellerEndIndex k
  have hkf : k ≤ f := le_zumkellerEndIndex k
  by_cases hkf_eq : k = f
  · rw [hkf_eq, Icc_self, prod_singleton]; linarith [hc f hkf]
  · set m := f - 1
    have hsucc : m + 1 = f := by omega
    rw [← hsucc, Finset.prod_Icc_succ_top (by omega : k ≤ m + 1)]
    have hdef : ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) < 2 := by
      rw [← sigma_div_consecPrimeProd_eq_prod,
        div_lt_iff₀ (Nat.cast_pos.mpr (consecPrimeProd_pos k m))]
      exact_mod_cast sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex (by omega) (by omega)
    have hlast_pos : 0 < 1 + 1 / (Nat.nth Nat.Prime (m + 1) : ℝ) := by
      have : (0 : ℝ) < Nat.nth Nat.Prime (m + 1) := Nat.cast_pos.mpr (Nat.prime_nth_prime _).pos
      positivity
    have hlast_le : 1 + 1 / (Nat.nth Nat.Prime (m + 1) : ℝ) ≤ c := hc (m + 1) (by omega)
    nlinarith

/-- For `1 ≤ k`, the consecutive prime product up to `zumkellerEndIndex k` satisfies
`3 / (2 * π^2) < φ(A_k) / A_k`. -/
theorem three_div_two_pi_sq_lt_totient_div_consecPrimeProd {k : ℕ} (hk : 1 ≤ k) :
    3 / (2 * Real.pi ^ 2) <
      ((consecPrimeProd k (zumkellerEndIndex k)).totient : ℝ) /
        (consecPrimeProd k (zumkellerEndIndex k) : ℝ) := by
  set f := zumkellerEndIndex k
  rw [totient_div_consecPrimeProd_eq]
  have hnum := prod_one_sub_inv_sq_gt_six_div_pi_sq hk (le_zumkellerEndIndex k)
  have hden_pos : 0 < ∏ j ∈ Icc k f, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
    prod_pos fun j _ ↦ by
      have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
      positivity
  have hden_le : ∏ j ∈ Icc k f, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) ≤ 4 := by
    have := prod_one_add_inv_le_of_zumkellerEndIndex (k := k) (c := 2) (fun j _ ↦ by
      have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
        exact_mod_cast (Nat.prime_nth_prime j).two_le
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp]) (by norm_num)
    linarith
  calc 3 / (2 * Real.pi ^ 2) = (6 / Real.pi ^ 2) / 4 := by ring
    _ ≤ (6 / Real.pi ^ 2) / ∏ j ∈ Icc k f, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ < (∏ j ∈ Icc k f, (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2)) /
          ∏ j ∈ Icc k f, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
        div_lt_div_of_pos_right hnum hden_pos

/-- For every `1 ≤ k`, `oddZumkellerProd k` satisfies `3 / (2 * π^2) < φ(C_k) / C_k`. -/
theorem three_div_two_pi_sq_lt_totient_div_oddZumkellerProd {k : ℕ} (hk : 1 ≤ k) :
    3 / (2 * Real.pi ^ 2) <
      ((oddZumkellerProd k).totient : ℝ) / (oddZumkellerProd k : ℝ) := by
  set f := zumkellerEndIndex k
  have hkf_lt : k < f := lt_zumkellerEndIndex hk
  have hf2 : 2 ≤ f := by omega
  rw [oddZumkellerProd_def, totient_div_consecPrimeProd_eq]
  have hnum := prod_one_sub_inv_sq_gt_six_div_pi_sq hk (by omega : k ≤ f + 1)
  have hden_pos : 0 < ∏ j ∈ Icc k (f + 1), (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
    prod_pos fun j _ ↦ by
      have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
      positivity
  have hden_le : ∏ j ∈ Icc k (f + 1), (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) ≤ 4 := by
    set m := f - 1
    have hsucc : m + 1 = f := by omega
    rw [Finset.prod_Icc_succ_top (by omega : k ≤ f + 1), ← hsucc,
      Finset.prod_Icc_succ_top (by omega : k ≤ m + 1), hsucc]
    have hdef : ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) < 2 := by
      rw [← sigma_div_consecPrimeProd_eq_prod,
        div_lt_iff₀ (Nat.cast_pos.mpr (consecPrimeProd_pos k m))]
      exact_mod_cast sigma_one_consecPrimeProd_lt_of_lt_zumkellerEndIndex (by omega) (by omega)
    have hdef_nn : 0 ≤ ∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
      prod_nonneg fun j _ ↦ by
        have : (0 : ℝ) < Nat.nth Nat.Prime j := Nat.cast_pos.mpr (Nat.prime_nth_prime j).pos
        positivity
    have hpf : 1 + 1 / (Nat.nth Nat.Prime f : ℝ) ≤ 6 / 5 := by
      have hp : (5 : ℝ) ≤ (Nat.nth Nat.Prime f : ℝ) := by exact_mod_cast nth_prime_ge_five hf2
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hp]
    have hpf1 : 1 + 1 / (Nat.nth Nat.Prime (f + 1) : ℝ) ≤ 6 / 5 := by
      have hp : (5 : ℝ) ≤ (Nat.nth Nat.Prime (f + 1) : ℝ) := by
        exact_mod_cast nth_prime_ge_five (by omega)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hp]
    have hpf_nn : 0 ≤ 1 + 1 / (Nat.nth Nat.Prime f : ℝ) := by
      have : (0 : ℝ) < Nat.nth Nat.Prime f := Nat.cast_pos.mpr (Nat.prime_nth_prime f).pos
      positivity
    have hpf1_nn : 0 ≤ 1 + 1 / (Nat.nth Nat.Prime (f + 1) : ℝ) := by
      have : (0 : ℝ) < Nat.nth Nat.Prime (f + 1) :=
        Nat.cast_pos.mpr (Nat.prime_nth_prime (f + 1)).pos
      positivity
    have hstep1 : (∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ))) *
        (1 + 1 / (Nat.nth Nat.Prime f : ℝ)) ≤ 12 / 5 := by nlinarith
    have hstep1_nn : 0 ≤ (∏ j ∈ Icc k m, (1 + 1 / (Nat.nth Nat.Prime j : ℝ))) *
        (1 + 1 / (Nat.nth Nat.Prime f : ℝ)) := mul_nonneg hdef_nn hpf_nn
    nlinarith
  calc 3 / (2 * Real.pi ^ 2) = (6 / Real.pi ^ 2) / 4 := by ring
    _ ≤ (6 / Real.pi ^ 2) / ∏ j ∈ Icc k (f + 1), (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ < (∏ j ∈ Icc k (f + 1), (1 - 1 / (Nat.nth Nat.Prime j : ℝ) ^ 2)) /
          ∏ j ∈ Icc k (f + 1), (1 + 1 / (Nat.nth Nat.Prime j : ℝ)) :=
        div_lt_div_of_pos_right hnum hden_pos

end TotientLowerBound

end Nat
