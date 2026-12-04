module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev Dyadic Prime-Counting Bounds and Prime Dirichlet Sums

This module develops finite prime-interval sets (`Nat.primesInIcc`, `Nat.primesInRealIcc`),
dyadic Chebyshev prime-counting and logarithmic moment bounds via both central binomial
divisibility (`Nat.centralBinom`) and Mathlib's `Chebyshev.theta_le_log4_mul_x`, and the
unshifted prime Dirichlet exponential sum `AnalyticNumberTheory.primeDirichletSum`:

- **Prime intervals (`Nat.primesInIcc`, `Nat.primesInRealIcc`)**: finite prime subsets of
  $[N_1, N_2] \cap \mathbb{N}$ and $[x_1, x_2] \cap \mathbb{N}$, with membership
  characterizations, empty-interval simplification, subset monotonicity, positivity of prime
  logarithms, and concrete witnesses `Nat.primesInIcc_two_three`,
  `Nat.primesInIcc_fourteen_sixteen`.
- **Chebyshev dyadic prime bounds**: divisibility of `Nat.centralBinom` by the product of primes
  in $(n, 2n]$ (`Nat.prod_primes_Ioc_dvd_centralBinom`), the logarithmic bound
  `Nat.sum_log_primes_Ioc_le`, dyadic prime-logarithm bounds via `Chebyshev.theta_le_log4_mul_x`
  (`Nat.sum_log_primesInIcc_dyadic_le`, `Nat.sum_log_primesInIcc_le`), dyadic prime-counting
  bounds (`Nat.card_primesInIcc_le`), and squared-logarithm bounds
  (`Nat.log_le_two_mul_log_of_mem_primesInIcc`, `Nat.sum_sq_log_primesInIcc_le`).
- **Prime Dirichlet exponential sum (`AnalyticNumberTheory.primeDirichletSum`)**: the finite sum
  $\sum_{p \in [N_1, N_2]} p^{-i\tau}$ with vanishing for $N_2 < N_1$, evaluation at $\tau = 0$,
  exponential representation, additive shift expansion, cardinality norm bound, and continuity.

## Main declarations

- `Nat.primesInIcc`, `Nat.primesInRealIcc`, `Nat.primesInIcc_two_three`,
  `Nat.primesInIcc_fourteen_sixteen`: prime interval finsets and concrete witnesses.
- `Nat.prod_primes_Ioc_dvd_centralBinom`, `Nat.prod_primes_Ioc_le_four_pow`,
  `Nat.sum_log_primes_Ioc_le`: central-binomial divisibility and prime-logarithm bound on
  $(n, 2n]$.
- `Nat.sum_log_primesInIcc_dyadic_le`, `Nat.sum_log_primesInIcc_le`,
  `Nat.sum_log_primesInIcc_le_two_log_two`: dyadic Chebyshev bounds for $\sum \log p$ over
  $[N_1, N_2] \subseteq [N, 2N]$.
- `Nat.card_primesInIcc_le`: dyadic prime-counting upper bound on $[N_1, N_2] \subseteq [N, 2N]$
  for $N \ge 2$.
- `Nat.log_le_two_mul_log_of_mem_primesInIcc`, `Nat.sum_sq_log_primesInIcc_le`: dyadic bounds on
  $\log p$ and $\sum (\log p)^2$.
- `AnalyticNumberTheory.primeDirichletSum`, `AnalyticNumberTheory.primeDirichletSum_of_lt`,
  `AnalyticNumberTheory.primeDirichletSum_zero_right`,
  `AnalyticNumberTheory.primeDirichletSum_eq_sum_exp`,
  `AnalyticNumberTheory.primeDirichletSum_add`,
  `AnalyticNumberTheory.primeDirichletSum_add_eq_sum_exp`,
  `AnalyticNumberTheory.norm_primeDirichletSum_le_card`,
  `AnalyticNumberTheory.continuous_primeDirichletSum`: unshifted prime Dirichlet exponential sum
  API.
-/

@[expose] public section

namespace Nat

/-! ### Prime Intervals -/

/-- The finite set of prime numbers in the closed natural-number interval $[N_1, N_2]$. -/
def primesInIcc (N₁ N₂ : ℕ) : Finset ℕ :=
  (Finset.Icc N₁ N₂).filter Nat.Prime

/-- Definitional equality for `Nat.primesInIcc`. -/
theorem primesInIcc_def (N₁ N₂ : ℕ) :
    primesInIcc N₁ N₂ = (Finset.Icc N₁ N₂).filter Nat.Prime :=
  rfl

/-- Membership characterization for `Nat.primesInIcc`. -/
@[simp, grind =]
theorem mem_primesInIcc {N₁ N₂ p : ℕ} :
    p ∈ primesInIcc N₁ N₂ ↔ N₁ ≤ p ∧ p ≤ N₂ ∧ p.Prime := by
  simp [primesInIcc, and_assoc]

/-- Every element of `Nat.primesInIcc` is prime. -/
theorem prime_of_mem_primesInIcc {N₁ N₂ p : ℕ} (hp : p ∈ primesInIcc N₁ N₂) : p.Prime :=
  (mem_primesInIcc.mp hp).2.2

/-- Every element of `Nat.primesInIcc` is at least `2`. -/
theorem two_le_of_mem_primesInIcc {N₁ N₂ p : ℕ} (hp : p ∈ primesInIcc N₁ N₂) :
    2 ≤ p :=
  (prime_of_mem_primesInIcc hp).two_le

/-- When `N₂ < N₁`, the prime interval `Nat.primesInIcc N₁ N₂` is empty. -/
@[simp, grind =]
theorem primesInIcc_eq_empty_of_lt {N₁ N₂ : ℕ} (h : N₂ < N₁) :
    primesInIcc N₁ N₂ = ∅ := by
  rw [primesInIcc_def, Finset.Icc_eq_empty_of_lt h, Finset.filter_empty]

/-- Interval monotonicity for `Nat.primesInIcc`. -/
theorem primesInIcc_subset_primesInIcc {N₁ N₂ M₁ M₂ : ℕ}
    (h₁ : M₁ ≤ N₁) (h₂ : N₂ ≤ M₂) :
    primesInIcc N₁ N₂ ⊆ primesInIcc M₁ M₂ :=
  Finset.filter_subset_filter _ (Finset.Icc_subset_Icc h₁ h₂)

/-- Every prime in `[N₁, N₂]` lies below any strict upper bound `N > N₂`. -/
theorem primesInIcc_subset_primesBelow {N₁ N₂ N : ℕ} (h : N₂ < N) :
    primesInIcc N₁ N₂ ⊆ primesBelow N := by
  intro p hp
  obtain ⟨_, hp_le, hp_prime⟩ := mem_primesInIcc.mp hp
  exact mem_primesBelow.mpr ⟨lt_of_le_of_lt hp_le h, hp_prime⟩

/-- Every prime in `[N₁, N₂]` lies in `Nat.primesLE N` whenever `N₂ ≤ N`. -/
theorem primesInIcc_subset_primesLE {N₁ N₂ N : ℕ} (h : N₂ ≤ N) :
    primesInIcc N₁ N₂ ⊆ primesLE N :=
  primesInIcc_subset_primesBelow (lt_succ_of_le h)

/-- The real logarithm of any element of `Nat.primesInIcc` is strictly positive. -/
theorem log_pos_of_mem_primesInIcc {N₁ N₂ p : ℕ} (hp : p ∈ primesInIcc N₁ N₂) :
    0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (prime_of_mem_primesInIcc hp).one_lt)

/-- The real logarithm of any element of `Nat.primesInIcc` is nonnegative. -/
theorem log_nonneg_of_mem_primesInIcc {N₁ N₂ p : ℕ} (hp : p ∈ primesInIcc N₁ N₂) :
    0 ≤ Real.log (p : ℝ) :=
  (log_pos_of_mem_primesInIcc hp).le

/-- The finite set of prime numbers in the closed real interval $[x_1, x_2]$. -/
noncomputable def primesInRealIcc (x₁ x₂ : ℝ) : Finset ℕ :=
  primesInIcc ⌈x₁⌉₊ ⌊x₂⌋₊

/-- Definitional equality for `Nat.primesInRealIcc`. -/
theorem primesInRealIcc_def (x₁ x₂ : ℝ) :
    primesInRealIcc x₁ x₂ = primesInIcc ⌈x₁⌉₊ ⌊x₂⌋₊ :=
  rfl

/-- Membership characterization for `Nat.primesInRealIcc`. -/
@[simp, grind =]
theorem mem_primesInRealIcc {x₁ x₂ : ℝ} {p : ℕ} :
    p ∈ primesInRealIcc x₁ x₂ ↔ x₁ ≤ (p : ℝ) ∧ (p : ℝ) ≤ x₂ ∧ p.Prime := by
  rw [primesInRealIcc_def, mem_primesInIcc]
  constructor
  · rintro ⟨h1, h2, hp⟩
    exact ⟨Nat.ceil_le.mp h1, (Nat.le_floor_iff' hp.ne_zero).mp h2, hp⟩
  · rintro ⟨h1, h2, hp⟩
    exact ⟨Nat.ceil_le.mpr h1, (Nat.le_floor_iff' hp.ne_zero).mpr h2, hp⟩

/-- At natural-number endpoints, `Nat.primesInRealIcc` agrees with `Nat.primesInIcc`. -/
@[simp, grind =]
theorem primesInRealIcc_natCast (N₁ N₂ : ℕ) :
    primesInRealIcc (N₁ : ℝ) (N₂ : ℝ) = primesInIcc N₁ N₂ := by
  rw [primesInRealIcc_def, Nat.ceil_natCast, Nat.floor_natCast]

/-- When `x₂ < x₁`, the real-endpoint prime interval `Nat.primesInRealIcc` is empty. -/
@[simp, grind =]
theorem primesInRealIcc_eq_empty_of_lt {x₁ x₂ : ℝ} (h : x₂ < x₁) :
    primesInRealIcc x₁ x₂ = ∅ := by
  ext p
  simp only [mem_primesInRealIcc, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 _
  exact absurd (h1.trans h2) h.not_ge

/-- Embedding of a real-endpoint prime interval `[x₁, x₂]` into an enclosing natural-number
prime interval `[N₁, N₂]`. -/
theorem primesInRealIcc_subset_primesInIcc {x₁ x₂ : ℝ} {N₁ N₂ : ℕ}
    (h₁ : (N₁ : ℝ) ≤ x₁) (h₂ : x₂ ≤ (N₂ : ℝ)) :
    primesInRealIcc x₁ x₂ ⊆ primesInIcc N₁ N₂ := by
  intro p hp
  obtain ⟨hx₁, hx₂, hp_prime⟩ := mem_primesInRealIcc.mp hp
  exact mem_primesInIcc.mpr ⟨Nat.cast_le.mp (h₁.trans hx₁), Nat.cast_le.mp (hx₂.trans h₂),
    hp_prime⟩

/-- Interval monotonicity for `Nat.primesInRealIcc`. -/
theorem primesInRealIcc_subset_primesInRealIcc {x₁ x₂ y₁ y₂ : ℝ}
    (h₁ : y₁ ≤ x₁) (h₂ : x₂ ≤ y₂) :
    primesInRealIcc x₁ x₂ ⊆ primesInRealIcc y₁ y₂ := by
  intro p hp
  obtain ⟨hx₁, hx₂, hp_prime⟩ := mem_primesInRealIcc.mp hp
  exact mem_primesInRealIcc.mpr ⟨h₁.trans hx₁, hx₂.trans h₂, hp_prime⟩

/-- Concrete non-empty prime interval witness: the primes in $[2, 3]$ are $\{2, 3\}$. -/
theorem primesInIcc_two_three : primesInIcc 2 3 = {2, 3} := by
  decide

/-- Concrete empty prime interval witness: $[14, 16]$ contains no primes. -/
theorem primesInIcc_fourteen_sixteen : primesInIcc 14 16 = ∅ := by
  decide

/-! ### Chebyshev Dyadic Prime Bounds -/

/-- Every prime in `(n, 2 * n]` divides `n.centralBinom`, so their product divides
`n.centralBinom`. -/
theorem prod_primes_Ioc_dvd_centralBinom (n : ℕ) :
    (∏ p ∈ Finset.Ioc n (2 * n) with p.Prime, p) ∣ n.centralBinom := by
  rw [centralBinom_eq_two_mul_choose]
  refine Finset.prod_primes_dvd _ (fun _ hp ↦ (Finset.mem_filter.mp hp).2.prime) fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  exact hp.2.dvd_choose hp.1.1 (by omega) hp.1.2

/-- The product of primes in `(n, 2 * n]` is at most `4 ^ n`. -/
theorem prod_primes_Ioc_le_four_pow (n : ℕ) :
    (∏ p ∈ Finset.Ioc n (2 * n) with p.Prime, p) ≤ 4 ^ n :=
  (Nat.le_of_dvd (centralBinom_pos n) (prod_primes_Ioc_dvd_centralBinom n)).trans
    (centralBinom_le_four_pow n)

/-- Chebyshev central-binomial bound on `(n, 2 * n]`:
`∑ p ∈ Ioc n (2 * n) with p.Prime, log p ≤ 2 * log 2 * n`. -/
theorem sum_log_primes_Ioc_le (n : ℕ) :
    ∑ p ∈ Finset.Ioc n (2 * n) with p.Prime, Real.log (p : ℝ) ≤
      2 * Real.log 2 * (n : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ Finset.Ioc n (2 * n) with p.Prime, p : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ hp ↦ Nat.Prime.pos (Finset.mem_filter.mp hp).2)
  have hprod_le :
      ((∏ p ∈ Finset.Ioc n (2 * n) with p.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast prod_primes_Ioc_le_four_pow n
  calc
    ∑ p ∈ Finset.Ioc n (2 * n) with p.Prime, Real.log (p : ℝ)
        = Real.log ((∏ p ∈ Finset.Ioc n (2 * n) with p.Prime, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro p hp
          exact Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero (Finset.mem_filter.mp hp).2)
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hprod_le
    _ = 2 * Real.log 2 * (n : ℝ) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, Real.log_pow]
          push_cast
          ring

/-- Dyadic Chebyshev prime-logarithm bound on `[N, 2 * N]`, proved from
`Chebyshev.theta_le_log4_mul_x`. -/
theorem sum_log_primesInIcc_dyadic_le (N : ℕ) :
    ∑ p ∈ primesInIcc N (2 * N), Real.log (p : ℝ) ≤ 4 * Real.log 2 * (N : ℝ) := by
  have hsub : primesInIcc N (2 * N) ⊆ primesLE (2 * N) := primesInIcc_subset_primesLE le_rfl
  have hle : ∑ p ∈ primesInIcc N (2 * N), Real.log (p : ℝ) ≤
      ∑ p ∈ primesLE (2 * N), Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
      Real.log_natCast_nonneg p
  have htheta :
      ∑ p ∈ primesLE (2 * N), Real.log (p : ℝ) = Chebyshev.theta ((2 * N : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
  have hbound := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (2 * N))
  have hlog4 : Real.log 4 * ((2 * N : ℕ) : ℝ) = 4 * Real.log 2 * (N : ℝ) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  linarith

/-- Sharp dyadic Chebyshev prime-logarithm bound on `[N₁, N₂] ⊆ [N, 2 * N]`. -/
theorem sum_log_primesInIcc_le {N N₁ N₂ : ℕ} (hN₁ : N ≤ N₁) (hN₂ : N₂ ≤ 2 * N) :
    ∑ p ∈ primesInIcc N₁ N₂, Real.log (p : ℝ) ≤ 4 * Real.log 2 * (N : ℝ) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (primesInIcc_subset_primesInIcc hN₁ hN₂)
    fun p hp _ ↦ log_nonneg_of_mem_primesInIcc hp).trans (sum_log_primesInIcc_dyadic_le N)

/-- Sharper `(2 * log 2) * N` prime-logarithm bound when `N < N₁` and `N₂ ≤ 2 * N`. -/
theorem sum_log_primesInIcc_le_two_log_two {N N₁ N₂ : ℕ}
    (hN₁ : N < N₁) (hN₂ : N₂ ≤ 2 * N) :
    ∑ p ∈ primesInIcc N₁ N₂, Real.log (p : ℝ) ≤ 2 * Real.log 2 * (N : ℝ) := by
  have hsub : primesInIcc N₁ N₂ ⊆ (Finset.Ioc N (2 * N)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp1, hp2, hprime⟩ := mem_primesInIcc.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hN₁ hp1, hp2.trans hN₂⟩, hprime⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
    Real.log_natCast_nonneg p).trans (sum_log_primes_Ioc_le N)

/-- Lower bound `log N ≤ log p` for any prime `p ∈ primesInIcc N₁ N₂` with `N ≤ N₁`. -/
theorem log_le_log_of_mem_primesInIcc {N N₁ N₂ p : ℕ} (hN₁ : N ≤ N₁)
    (hp : p ∈ primesInIcc N₁ N₂) :
    Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
  by_cases hN : N = 0
  · subst hN
    simpa using log_nonneg_of_mem_primesInIcc hp
  · have hp_ge : N ≤ p := hN₁.trans (mem_primesInIcc.mp hp).1
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) (Nat.cast_le.mpr hp_ge)

/-- Sharp dyadic Chebyshev prime-counting upper bound on `[N₁, N₂] ⊆ [N, 2 * N]` for
`2 ≤ N`. -/
theorem card_primesInIcc_le {N N₁ N₂ : ℕ}
    (hN : 2 ≤ N) (hN₁ : N ≤ N₁) (hN₂ : N₂ ≤ 2 * N) :
    ((primesInIcc N₁ N₂).card : ℝ) ≤ 4 * Real.log 2 * (N : ℝ) / Real.log (N : ℝ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by lia))
  rw [le_div_iff₀ hlogN_pos]
  calc
    ((primesInIcc N₁ N₂).card : ℝ) * Real.log (N : ℝ)
        = ∑ _ ∈ primesInIcc N₁ N₂, Real.log (N : ℝ) := by simp
    _ ≤ ∑ p ∈ primesInIcc N₁ N₂, Real.log (p : ℝ) :=
          Finset.sum_le_sum fun p hp ↦ log_le_log_of_mem_primesInIcc hN₁ hp
    _ ≤ 4 * Real.log 2 * (N : ℝ) := sum_log_primesInIcc_le hN₁ hN₂

/-- Upper bound `log p ≤ 2 * log N` for every prime `p ∈ primesInIcc N₁ N₂` with
`N₂ ≤ 2 * N` and `2 ≤ N`. -/
theorem log_le_two_mul_log_of_mem_primesInIcc {N N₁ N₂ p : ℕ}
    (hN : 2 ≤ N) (hN₂ : N₂ ≤ 2 * N) (hp : p ∈ primesInIcc N₁ N₂) :
    Real.log (p : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_primesInIcc hp).pos
  have hp_le : (p : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hp_nat : p ≤ N * N :=
      (mem_primesInIcc.mp hp).2.1.trans (hN₂.trans (Nat.mul_le_mul_right N hN))
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr hp_nat
  calc
    Real.log (p : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hp_pos hp_le
    _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num

/-- Sharp dyadic Chebyshev squared-logarithm bound on `[N₁, N₂] ⊆ [N, 2 * N]` for
`2 ≤ N`. -/
theorem sum_sq_log_primesInIcc_le {N N₁ N₂ : ℕ}
    (hN : 2 ≤ N) (hN₁ : N ≤ N₁) (hN₂ : N₂ ≤ 2 * N) :
    ∑ p ∈ primesInIcc N₁ N₂, (Real.log (p : ℝ)) ^ 2 ≤
      8 * Real.log 2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by lia))
  calc
    ∑ p ∈ primesInIcc N₁ N₂, (Real.log (p : ℝ)) ^ 2
        = ∑ p ∈ primesInIcc N₁ N₂, Real.log (p : ℝ) * Real.log (p : ℝ) := by
          simp only [sq]
    _ ≤ ∑ p ∈ primesInIcc N₁ N₂, (2 * Real.log (N : ℝ)) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          exact mul_le_mul_of_nonneg_right (log_le_two_mul_log_of_mem_primesInIcc hN hN₂ hp)
            (log_nonneg_of_mem_primesInIcc hp)
    _ = (2 * Real.log (N : ℝ)) * ∑ p ∈ primesInIcc N₁ N₂, Real.log (p : ℝ) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 * Real.log (N : ℝ)) * (4 * Real.log 2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_log_primesInIcc_le hN₁ hN₂) (by positivity)
    _ = 8 * Real.log 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

end Nat

namespace AnalyticNumberTheory

/-! ### Prime Dirichlet Exponential Sum -/

/-- Unshifted prime Dirichlet exponential sum $\sum_{N_1 \le p \le N_2} p^{-i\tau}$ over
primes in `[N₁, N₂]`. -/
noncomputable def primeDirichletSum (N₁ N₂ : ℕ) (τ : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesInIcc N₁ N₂, (p : ℂ) ^ (-(Complex.I * (τ : ℂ)))

/-- Definitional equality for `AnalyticNumberTheory.primeDirichletSum`. -/
theorem primeDirichletSum_def (N₁ N₂ : ℕ) (τ : ℝ) :
    primeDirichletSum N₁ N₂ τ =
      ∑ p ∈ Nat.primesInIcc N₁ N₂, (p : ℂ) ^ (-(Complex.I * (τ : ℂ))) :=
  rfl

/-- When `N₂ < N₁`, `AnalyticNumberTheory.primeDirichletSum N₁ N₂ τ` vanishes. -/
@[simp, grind =]
theorem primeDirichletSum_of_lt {N₁ N₂ : ℕ} (h : N₂ < N₁) (τ : ℝ) :
    primeDirichletSum N₁ N₂ τ = 0 := by
  rw [primeDirichletSum_def, Nat.primesInIcc_eq_empty_of_lt h, Finset.sum_empty]

/-- At frequency `τ = 0`, `AnalyticNumberTheory.primeDirichletSum` equals the prime count
`(Nat.primesInIcc N₁ N₂).card`. -/
@[simp, grind =]
theorem primeDirichletSum_zero_right (N₁ N₂ : ℕ) :
    primeDirichletSum N₁ N₂ 0 = ((Nat.primesInIcc N₁ N₂).card : ℂ) := by
  simp [primeDirichletSum_def]

private lemma prime_cpow_neg_I_mul_eq_exp {p : ℕ} (hp : p.Prime) (τ : ℝ) :
    (p : ℂ) ^ (-(Complex.I * (τ : ℂ))) =
      Complex.exp (-Complex.I * (τ : ℂ) * Real.log (p : ℝ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.natCast_log]
  congr 1
  ring

/-- Exponential representation of `AnalyticNumberTheory.primeDirichletSum`:
`primeDirichletSum N₁ N₂ τ = ∑ p ∈ primesInIcc N₁ N₂, exp (-I * τ * log p)`. -/
theorem primeDirichletSum_eq_sum_exp (N₁ N₂ : ℕ) (τ : ℝ) :
    primeDirichletSum N₁ N₂ τ =
      ∑ p ∈ Nat.primesInIcc N₁ N₂,
        Complex.exp (-Complex.I * (τ : ℂ) * Real.log (p : ℝ)) := by
  rw [primeDirichletSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact prime_cpow_neg_I_mul_eq_exp (Nat.prime_of_mem_primesInIcc hp) τ

/-- Additive frequency factorization for `AnalyticNumberTheory.primeDirichletSum`. -/
theorem primeDirichletSum_add (N₁ N₂ : ℕ) (τ₁ τ₂ : ℝ) :
    primeDirichletSum N₁ N₂ (τ₁ + τ₂) =
      ∑ p ∈ Nat.primesInIcc N₁ N₂,
        (p : ℂ) ^ (-(Complex.I * (τ₁ : ℂ))) *
          (p : ℂ) ^ (-(Complex.I * (τ₂ : ℂ))) := by
  rw [primeDirichletSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesInIcc hp).ne_zero
  rw [show -(Complex.I * ((τ₁ + τ₂ : ℝ) : ℂ)) =
      -(Complex.I * (τ₁ : ℂ)) + -(Complex.I * (τ₂ : ℂ)) by push_cast; ring,
    Complex.cpow_add _ _ hp_ne]

/-- Additive frequency factorization of `AnalyticNumberTheory.primeDirichletSum` with an
exponential shift factor. -/
theorem primeDirichletSum_add_eq_sum_exp (N₁ N₂ : ℕ) (τ₁ τ₂ : ℝ) :
    primeDirichletSum N₁ N₂ (τ₁ + τ₂) =
      ∑ p ∈ Nat.primesInIcc N₁ N₂,
        (p : ℂ) ^ (-(Complex.I * (τ₁ : ℂ))) *
          Complex.exp (-Complex.I * (τ₂ : ℂ) * Real.log (p : ℝ)) := by
  rw [primeDirichletSum_add]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [prime_cpow_neg_I_mul_eq_exp (Nat.prime_of_mem_primesInIcc hp) τ₂]

/-- Trivial triangle-inequality norm bound for `AnalyticNumberTheory.primeDirichletSum`. -/
theorem norm_primeDirichletSum_le_card (N₁ N₂ : ℕ) (τ : ℝ) :
    ‖primeDirichletSum N₁ N₂ τ‖ ≤ ((Nat.primesInIcc N₁ N₂).card : ℝ) := by
  rw [primeDirichletSum_eq_sum_exp]
  calc
    ‖∑ p ∈ Nat.primesInIcc N₁ N₂,
        Complex.exp (-Complex.I * (τ : ℂ) * Real.log (p : ℝ))‖
        ≤ ∑ p ∈ Nat.primesInIcc N₁ N₂,
            ‖Complex.exp (-Complex.I * (τ : ℂ) * Real.log (p : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _ ∈ Nat.primesInIcc N₁ N₂, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [show (-Complex.I * (τ : ℂ) * Real.log (p : ℝ)) =
              ((-(τ * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
    _ = ((Nat.primesInIcc N₁ N₂).card : ℝ) := by simp

/-- Continuity of `τ ↦ primeDirichletSum N₁ N₂ τ` on `ℝ`. -/
@[fun_prop]
theorem continuous_primeDirichletSum (N₁ N₂ : ℕ) :
    Continuous (primeDirichletSum N₁ N₂) := by
  rw [show primeDirichletSum N₁ N₂ = fun τ : ℝ ↦
      ∑ p ∈ Nat.primesInIcc N₁ N₂,
        Complex.exp (-Complex.I * (τ : ℂ) * Real.log (p : ℝ))
    from funext (primeDirichletSum_eq_sum_exp N₁ N₂)]
  fun_prop

end AnalyticNumberTheory
