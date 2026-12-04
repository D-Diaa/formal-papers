module

public import PaperLib.NumberTheory.Diophantine.TriangularMultiples.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Modular Remainder Sets and Divisor Classifications for Triangular Multiples

This module develops the modular remainder theory and divisor classifications for multiplicative
relations $k \, T(t) = T(\xi)$ between ordinary triangular numbers $T(n) = n(n + 1)/2$. For a
modulus $k \in \mathbb{N}$, `PaperLib.Nat.triMultipleRemainders k` collects the residues
$\xi \bmod k$ realized by positive solutions $(t, \xi) \in \mathbb{Z}_{>0}^2$ to
$k \, T(t) = T(\xi)$.

For nonsquare $k > 1$, the reflected Pell step induces a fixed-point-free involution
$\mu \mapsto k - 1 - \mu$ on `PaperLib.Nat.triMultipleRemainders k`, showing that $0$ and $k - 1$
always appear, that the cardinality is even and at least $2$, and that
$2 \sum_{\mu \in R_k} \mu = (k - 1)|R_k|$. Every positive solution induces a coprime divisor
factorization $k = d_1 d_2$ via $d_1 = \gcd(\xi, k)$ and $d_2 = k / d_1$ with
$d_2 y = d_1 x + 1$ and $x y = t(t + 1)$, which collapses $R_k$ to $\{0, k - 1\}$ whenever no
nontrivial coprime factorization admits a solution (in particular, for every nonsquare prime
power $p^n$, including primes and odd prime powers). Conversely, we establish algebraic identities
for the three quadratic families $k = s^2 + 1$, $k = s^2 - 1$, and $k = s^2 - 2$ and show that
$|R_k| \ge 4$ occurs in each family (witnessed by $k = 145, 120, 287$), prove
$|R_{n(n+1)}| \ge 4$ for all $n \ge 2$, and derive factor-induced divisibility and
triangular-quotient criteria for $k = n f$.

## Main declarations

- **Remainder set & membership API**: `PaperLib.Nat.triMultipleRemainders`,
  `PaperLib.Nat.triMultipleRemainders_def`, `PaperLib.Nat.mem_triMultipleRemainders_iff`,
  `PaperLib.Nat.lt_of_mem_triMultipleRemainders`,
  `PaperLib.Nat.mem_triMultipleRemainders_of_mul_triangular_eq`,
  `PaperLib.Nat.mem_triMultipleRemainders_iff_nonneg`, `PaperLib.Nat.triMultipleRemainders_zero`,
  `PaperLib.Nat.triMultipleRemainders_one`,
  `PaperLib.Nat.dvd_mul_add_one_of_mem_triMultipleRemainders`.
- **Complement involution, parity & sum identity**:
  `PaperLib.Nat.zero_mem_triMultipleRemainders`, `PaperLib.Nat.sub_one_mem_triMultipleRemainders`,
  `PaperLib.Nat.sub_one_sub_mem_triMultipleRemainders`,
  `PaperLib.Nat.sub_one_sub_ne_self_of_mem_triMultipleRemainders`,
  `PaperLib.Nat.even_card_triMultipleRemainders`,
  `PaperLib.Nat.two_dvd_card_triMultipleRemainders`,
  `PaperLib.Nat.two_le_card_triMultipleRemainders`,
  `PaperLib.Nat.two_mul_sum_triMultipleRemainders`, `PaperLib.Nat.sum_triMultipleRemainders_eq`.
- **Coprime divisor & prime-power classifications**:
  `PaperLib.Nat.exists_coprime_factorization_of_mul_triangular_eq`,
  `PaperLib.Nat.mul_triangular_eq_of_coprime_factorization`,
  `PaperLib.Nat.triMultipleRemainders_eq_of_no_nontrivial_divisor_sol`,
  `PaperLib.Nat.card_triMultipleRemainders_of_no_nontrivial_divisor_sol`,
  `PaperLib.Nat.triMultipleRemainders_eq_of_isPrimePow`,
  `PaperLib.Nat.card_triMultipleRemainders_of_isPrimePow`,
  `PaperLib.Nat.triMultipleRemainders_eq_of_prime`,
  `PaperLib.Nat.card_triMultipleRemainders_of_prime`,
  `PaperLib.Nat.not_isSquare_prime_pow_odd`, `PaperLib.Nat.triMultipleRemainders_prime_pow_odd`,
  `PaperLib.Nat.card_triMultipleRemainders_prime_pow_odd`.
- **Quadratic parametric families & counterexamples**: `PaperLib.Nat.not_isSquare_sq_add_one`,
  `PaperLib.Nat.not_isSquare_sq_sub_one`, `PaperLib.Nat.not_isSquare_sq_sub_two`,
  `PaperLib.Nat.mul_triangular_eq_sq_add_one_left`,
  `PaperLib.Nat.mul_triangular_eq_sq_add_one_right`,
  `PaperLib.Nat.mul_triangular_eq_sq_sub_one_left`,
  `PaperLib.Nat.mul_triangular_eq_sq_sub_one_right`,
  `PaperLib.Nat.mul_triangular_eq_sq_sub_two_left`,
  `PaperLib.Nat.mul_triangular_eq_sq_sub_two_right`, `PaperLib.Nat.triMultipleRemainders_145`,
  `PaperLib.Nat.card_triMultipleRemainders_145`,
  `PaperLib.Nat.four_le_card_triMultipleRemainders_120`, `PaperLib.Nat.triMultipleRemainders_287`,
  `PaperLib.Nat.card_triMultipleRemainders_287`.
- **Twice-triangular multipliers**: `PaperLib.Nat.not_isSquare_mul_succ`,
  `PaperLib.Nat.mul_triangular_twice_triangular_middle`,
  `PaperLib.Nat.mod_twice_triangular_middle`,
  `PaperLib.Nat.mul_triangular_twice_triangular_upper`,
  `PaperLib.Nat.mod_twice_triangular_upper`, `PaperLib.Nat.twice_triangular_remainders_subset`,
  `PaperLib.Nat.four_le_card_triMultipleRemainders_twice_triangular`.
- **Factor-induced congruences ($k = n f$)**:
  `PaperLib.Nat.dvd_of_mul_eq_of_mul_triangular_eq`,
  `PaperLib.Nat.dvd_of_mul_sub_one_eq_of_mul_triangular_eq`,
  `PaperLib.Nat.dvd_of_mod_eq_mul_of_mul_triangular_eq`,
  `PaperLib.Nat.dvd_of_mod_eq_mul_sub_one_of_mul_triangular_eq`,
  `PaperLib.Nat.dvd_mod_of_mod_eq_mul_of_mul_triangular_eq`,
  `PaperLib.Nat.int_dvd_mod_of_mod_eq_mul_sub_one_of_mul_triangular_eq`,
  `PaperLib.Nat.dvd_mod_of_mod_eq_mul_sub_one_of_mul_triangular_eq`,
  `PaperLib.Nat.subset_triMultipleRemainders_of_triangular_quot_add`,
  `PaperLib.Nat.four_le_card_triMultipleRemainders_of_triangular_quot_add`,
  `PaperLib.Nat.subset_triMultipleRemainders_of_triangular_quot_sub`,
  `PaperLib.Nat.four_le_card_triMultipleRemainders_of_triangular_quot_sub`,
  `PaperLib.Nat.exists_factor_triMultipleRemainders`.
-/

public section

namespace PaperLib.Nat

private lemma lt_of_mul_self_lt {a b : ℕ} (h : a * a < b * b) : a < b := by
  by_contra! hle
  exact absurd (Nat.mul_self_le_mul_self hle) (not_le_of_gt h)

private lemma mul_triangular_eq_of_eq {k t ξ : ℕ}
    (h : k * (t * (t + 1)) = ξ * (ξ + 1)) : k * triangular t = triangular ξ := by
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  calc
    2 * (k * triangular t) = k * (2 * triangular t) := by ring
    _ = k * (t * (t + 1)) := by rw [two_mul_triangular]
    _ = ξ * (ξ + 1) := h
    _ = 2 * triangular ξ := by rw [two_mul_triangular]

private lemma mul_succ_eq_of_mul_triangular_eq {k t ξ : ℕ}
    (hsol : k * triangular t = triangular ξ) : k * (t * (t + 1)) = ξ * (ξ + 1) := by
  calc
    k * (t * (t + 1)) = k * (2 * triangular t) := by rw [two_mul_triangular]
    _ = 2 * (k * triangular t) := by ring
    _ = 2 * triangular ξ := congrArg (2 * ·) hsol
    _ = ξ * (ξ + 1) := by rw [two_mul_triangular]

private lemma card_four_eq_of_lt {b c d : ℕ}
    (hb : 0 < b) (hc : 0 < c) (hbd : b < d) (hcd : c < d) (hbc : b ≠ c) :
    ({0, b, c, d} : Finset ℕ).card = 4 := by
  classical
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega

section RemainderSet

/-- The finite set $R_k \subseteq \{0, \dots, k - 1\}$ of modular remainders $\xi \bmod k$
realized by positive solutions $(t, \xi) \in \mathbb{Z}_{>0}^2$ to $k \, T(t) = T(\xi)$. -/
@[expose] noncomputable def triMultipleRemainders (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range k).filter fun μ ↦
    ∃ t ξ : ℕ, 0 < t ∧ 0 < ξ ∧ k * triangular t = triangular ξ ∧ ξ % k = μ

/-- Defining formula for `PaperLib.Nat.triMultipleRemainders`. -/
theorem triMultipleRemainders_def (k : ℕ) :
    triMultipleRemainders k = by
      classical
      exact (Finset.range k).filter fun μ ↦
        ∃ t ξ : ℕ, 0 < t ∧ 0 < ξ ∧ k * triangular t = triangular ξ ∧ ξ % k = μ := rfl

/-- Membership criterion for `PaperLib.Nat.triMultipleRemainders`. -/
@[grind =]
theorem mem_triMultipleRemainders_iff {k μ : ℕ} :
    μ ∈ triMultipleRemainders k ↔
      μ < k ∧ ∃ t ξ : ℕ, 0 < t ∧ 0 < ξ ∧ k * triangular t = triangular ξ ∧ ξ % k = μ := by
  classical
  simp [triMultipleRemainders]

/-- Every element of `PaperLib.Nat.triMultipleRemainders k` is strictly less than `k`. -/
theorem lt_of_mem_triMultipleRemainders {k μ : ℕ} (hμ : μ ∈ triMultipleRemainders k) : μ < k :=
  (mem_triMultipleRemainders_iff.mp hμ).1

/-- Any positive solution $(t, \xi)$ to $k \, T(t) = T(\xi)$ with $k > 0$ places $\xi \bmod k$ in
`PaperLib.Nat.triMultipleRemainders k`. -/
theorem mem_triMultipleRemainders_of_mul_triangular_eq {k t ξ : ℕ}
    (hk : 0 < k) (ht : 0 < t) (hxi : 0 < ξ) (hsol : k * triangular t = triangular ξ) :
    ξ % k ∈ triMultipleRemainders k :=
  mem_triMultipleRemainders_iff.mpr ⟨Nat.mod_lt ξ hk, t, ξ, ht, hxi, hsol, rfl⟩

/-- For nonsquare $k > 1$, membership in `PaperLib.Nat.triMultipleRemainders k` is unchanged if
$(t, \xi)$ is allowed to range over all nonnegative integer pairs $\mathbb{N}^2$. -/
theorem mem_triMultipleRemainders_iff_nonneg {k μ : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    μ ∈ triMultipleRemainders k ↔
      μ < k ∧ ∃ t ξ : ℕ, k * triangular t = triangular ξ ∧ ξ % k = μ := by
  refine ⟨fun h ↦ ?_, fun ⟨hμ, t, ξ, hsol, hmod⟩ ↦ ?_⟩
  · obtain ⟨hμ, t, ξ, _, _, hsol, hmod⟩ := mem_triMultipleRemainders_iff.mp h
    exact ⟨hμ, t, ξ, hsol, hmod⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [triangular_zero, mul_zero, eq_comm, triangular_eq_zero_iff] at hsol
      rw [hsol, Nat.zero_mod] at hmod
      obtain ⟨t', ξ', ht', hxi', hsol', hmod'⟩ := exists_pos_mul_triangular_eq_mod_zero hk hnsq
      exact mem_triMultipleRemainders_iff.mpr ⟨hμ, t', ξ', ht', hxi', hsol', hmod'.trans hmod⟩
    · rcases Nat.eq_zero_or_pos ξ with rfl | hxi
      · rw [Nat.zero_mod] at hmod
        obtain ⟨t', ξ', ht', hxi', hsol', hmod'⟩ := exists_pos_mul_triangular_eq_mod_zero hk hnsq
        exact mem_triMultipleRemainders_iff.mpr ⟨hμ, t', ξ', ht', hxi', hsol', hmod'.trans hmod⟩
      · exact mem_triMultipleRemainders_iff.mpr ⟨hμ, t, ξ, ht, hxi, hsol, hmod⟩

/-- Degenerate modulus $k = 0$: `PaperLib.Nat.triMultipleRemainders 0` is empty. -/
@[simp]
theorem triMultipleRemainders_zero : triMultipleRemainders 0 = ∅ := by
  ext μ; simp [mem_triMultipleRemainders_iff]

/-- Degenerate modulus $k = 1$: `PaperLib.Nat.triMultipleRemainders 1 = {0}`. -/
@[simp]
theorem triMultipleRemainders_one : triMultipleRemainders 1 = {0} := by
  ext μ
  simp only [mem_triMultipleRemainders_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hlt, _⟩ ↦ by omega, fun h ↦ ?_⟩
  subst h
  exact ⟨by decide, 1, 1, by decide, by decide, by decide, by decide⟩

/-- Every remainder $\mu \in R_k$ satisfies $k \mid \mu(\mu + 1)$. -/
theorem dvd_mul_add_one_of_mem_triMultipleRemainders {k μ : ℕ}
    (hμ : μ ∈ triMultipleRemainders k) : k ∣ μ * (μ + 1) := by
  obtain ⟨hμ_lt, t, ξ, _, _, hsol, hmod⟩ := mem_triMultipleRemainders_iff.mp hμ
  have hmul := mul_succ_eq_of_mul_triangular_eq hsol
  have h1 : (ξ * (ξ + 1)) % k = (μ * (μ + 1)) % k := by
    rw [Nat.mul_mod, Nat.add_mod ξ 1 k, hmod, Nat.mul_mod μ (μ + 1) k, Nat.add_mod μ 1 k,
      Nat.mod_eq_of_lt hμ_lt]
  rw [Nat.dvd_iff_mod_eq_zero, ← h1, ← hmul, Nat.mul_mod_right]

end RemainderSet

section ComplementInvolution

/-- For every nonsquare $k > 1$, $0 \in R_k$. -/
theorem zero_mem_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    0 ∈ triMultipleRemainders k := by
  obtain ⟨t, ξ, ht, hxi, hsol, hmod⟩ := exists_pos_mul_triangular_eq_mod_zero hk hnsq
  exact hmod ▸ mem_triMultipleRemainders_of_mul_triangular_eq (by omega) ht hxi hsol

/-- For every nonsquare $k > 1$, $k - 1 \in R_k$. -/
theorem sub_one_mem_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    k - 1 ∈ triMultipleRemainders k := by
  obtain ⟨t, ξ, ht, hxi, hsol, hmod⟩ := exists_pos_mul_triangular_eq_mod_sub_one hk hnsq
  exact hmod ▸ mem_triMultipleRemainders_of_mul_triangular_eq (by omega) ht hxi hsol

/-- For every nonsquare $k > 1$, the complement map $\mu \mapsto k - 1 - \mu$ preserves $R_k$. -/
theorem sub_one_sub_mem_triMultipleRemainders {k μ : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k)
    (hμ : μ ∈ triMultipleRemainders k) : k - 1 - μ ∈ triMultipleRemainders k := by
  obtain ⟨_, t, ξ, _, _, hsol, rfl⟩ := mem_triMultipleRemainders_iff.mp hμ
  obtain ⟨t', ξ', ht', hxi', hsol', hmod'⟩ := exists_pos_mul_triangular_eq_complement hk hnsq hsol
  exact hmod' ▸ mem_triMultipleRemainders_of_mul_triangular_eq (by omega) ht' hxi' hsol'

/-- For every $k > 1$, the complement involution $\mu \mapsto k - 1 - \mu$ has no fixed points in
$R_k$. -/
theorem sub_one_sub_ne_self_of_mem_triMultipleRemainders {k μ : ℕ} (hk : 1 < k)
    (hμ : μ ∈ triMultipleRemainders k) : k - 1 - μ ≠ μ := by
  intro hfix
  have hμ_lt : μ < k := lt_of_mem_triMultipleRemainders hμ
  have hk_eq : (k : ℤ) = 2 * (μ : ℤ) + 1 := by omega
  obtain ⟨q, hq⟩ := dvd_mul_add_one_of_mem_triMultipleRemainders hμ
  have hdvd : (k : ℤ) ∣ (k : ℤ) ^ 2 - 1 := by
    refine ⟨4 * (q : ℤ), ?_⟩
    have hq' : ((μ * (μ + 1) : ℕ) : ℤ) = ((k * q : ℕ) : ℤ) := by exact_mod_cast hq
    push_cast at hq'
    linear_combination 4 * hq' + ((k : ℤ) + 2 * (μ : ℤ) + 1) * hk_eq
  have hdvd1 : (k : ℤ) ∣ 1 := by simpa using Int.dvd_sub ⟨k, sq (k : ℤ)⟩ hdvd
  have hk1 := Int.eq_one_of_dvd_one (by omega) hdvd1
  omega

/-- For every nonsquare $k > 1$, the cardinality $|R_k|$ is even. -/
theorem even_card_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    Even (triMultipleRemainders k).card := by
  classical
  set R := triMultipleRemainders k
  set R₁ := R.filter fun μ ↦ μ < k - 1 - μ
  set R₂ := R.filter fun μ ↦ ¬(μ < k - 1 - μ)
  have hcard : R₁.card = R₂.card := by
    refine Finset.card_bij (fun μ _ ↦ k - 1 - μ) ?_ ?_ ?_
    · intro μ hμ
      rw [Finset.mem_filter] at hμ ⊢
      have hμ_lt : μ < k := lt_of_mem_triMultipleRemainders hμ.1
      exact ⟨sub_one_sub_mem_triMultipleRemainders hk hnsq hμ.1, by omega⟩
    · intro μ₁ hμ₁ μ₂ hμ₂ heq
      have h1 : μ₁ < k := lt_of_mem_triMultipleRemainders (Finset.mem_filter.mp hμ₁).1
      have h2 : μ₂ < k := lt_of_mem_triMultipleRemainders (Finset.mem_filter.mp hμ₂).1
      omega
    · intro ν hν
      rw [Finset.mem_filter] at hν
      have hν_lt : ν < k := lt_of_mem_triMultipleRemainders hν.1
      have hne := sub_one_sub_ne_self_of_mem_triMultipleRemainders hk hν.1
      exact ⟨k - 1 - ν, Finset.mem_filter.mpr
        ⟨sub_one_sub_mem_triMultipleRemainders hk hnsq hν.1, by omega⟩, by omega⟩
  have hsum : R₁.card + R₂.card = R.card :=
    Finset.card_filter_add_card_filter_not (fun μ ↦ μ < k - 1 - μ) (s := R)
  exact ⟨R₁.card, by omega⟩

/-- For every nonsquare $k > 1$, $2 \mid |R_k|$. -/
theorem two_dvd_card_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    2 ∣ (triMultipleRemainders k).card :=
  (even_card_triMultipleRemainders hk hnsq).two_dvd

/-- For every nonsquare $k > 1$, $|R_k| \ge 2$. -/
theorem two_le_card_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    2 ≤ (triMultipleRemainders k).card := by
  classical
  have hsub : ({0, k - 1} : Finset ℕ) ⊆ triMultipleRemainders k := by
    intro μ hμ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl
    · exact zero_mem_triMultipleRemainders hk hnsq
    · exact sub_one_mem_triMultipleRemainders hk hnsq
  exact (Finset.card_pair (by omega : 0 ≠ k - 1)) ▸ Finset.card_le_card hsub

/-- Complement sum identity $2 \sum_{\mu \in R_k} \mu = (k - 1)|R_k|$ for nonsquare $k > 1$. -/
theorem two_mul_sum_triMultipleRemainders {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    2 * ∑ μ ∈ triMultipleRemainders k, μ = (k - 1) * (triMultipleRemainders k).card := by
  set R := triMultipleRemainders k
  have hinv : ∑ μ ∈ R, (k - 1 - μ) = ∑ μ ∈ R, μ := by
    refine Finset.sum_bij (fun μ _ ↦ k - 1 - μ)
      (fun μ hμ ↦ sub_one_sub_mem_triMultipleRemainders hk hnsq hμ) ?_ ?_ (fun _ _ ↦ rfl)
    · intro μ₁ hμ₁ μ₂ hμ₂ heq
      have h1 : μ₁ < k := lt_of_mem_triMultipleRemainders hμ₁
      have h2 : μ₂ < k := lt_of_mem_triMultipleRemainders hμ₂
      omega
    · intro ν hν
      have hν_lt : ν < k := lt_of_mem_triMultipleRemainders hν
      exact ⟨k - 1 - ν, sub_one_sub_mem_triMultipleRemainders hk hnsq hν, by omega⟩
  have hadd : (∑ μ ∈ R, μ) + (∑ μ ∈ R, (k - 1 - μ)) = ∑ μ ∈ R, (k - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    have hμ_lt : μ < k := lt_of_mem_triMultipleRemainders hμ
    omega
  rw [hinv, Finset.sum_const, smul_eq_mul, ← two_mul, mul_comm R.card (k - 1)] at hadd
  exact hadd

/-- Exact sum formula $\sum_{\mu \in R_k} \mu = (k - 1)(|R_k| / 2)$ for nonsquare $k > 1$. -/
theorem sum_triMultipleRemainders_eq {k : ℕ} (hk : 1 < k) (hnsq : ¬IsSquare k) :
    ∑ μ ∈ triMultipleRemainders k, μ = (k - 1) * ((triMultipleRemainders k).card / 2) := by
  have hdvd := two_dvd_card_triMultipleRemainders hk hnsq
  have htwo := two_mul_sum_triMultipleRemainders hk hnsq
  have hcard : (triMultipleRemainders k).card = 2 * ((triMultipleRemainders k).card / 2) :=
    (Nat.mul_div_cancel' hdvd).symm
  rw [hcard, ← mul_assoc, mul_comm (k - 1) 2, mul_assoc] at htwo
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwo

end ComplementInvolution

section CoprimeDivisorClassification

/-- Every solution $(t, \xi)$ with $k > 0$ and $\xi > 0$ to $k \, T(t) = T(\xi)$ induces a
coprime factorization $k = d_1 d_2$ with positive factors $x, y > 0$ satisfying $\xi = d_1 x$,
$\xi + 1 = d_2 y$, $d_2 y = d_1 x + 1$, and $x y = t(t + 1)$. -/
theorem exists_coprime_factorization_of_mul_triangular_eq {k t ξ : ℕ}
    (hk : 0 < k) (hxi : 0 < ξ) (hsol : k * triangular t = triangular ξ) :
    ∃ d₁ d₂ x y : ℕ, 0 < x ∧ 0 < y ∧ d₁ * d₂ = k ∧ Nat.Coprime d₁ d₂ ∧
      ξ = d₁ * x ∧ ξ + 1 = d₂ * y ∧ d₂ * y = d₁ * x + 1 ∧ x * y = t * (t + 1) := by
  set d₁ := Nat.gcd ξ k
  set d₂ := k / d₁
  have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right ξ hk
  have hd₁_dvd_k : d₁ ∣ k := Nat.gcd_dvd_right ξ k
  have hd₁_dvd_xi : d₁ ∣ ξ := Nat.gcd_dvd_left ξ k
  have hd₁₂ : d₁ * d₂ = k := Nat.mul_div_cancel' hd₁_dvd_k
  set x := ξ / d₁
  have hx : ξ = d₁ * x := (Nat.mul_div_cancel' hd₁_dvd_xi).symm
  have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hx; omega
  have h2 := mul_succ_eq_of_mul_triangular_eq hsol
  have hdvd_prod : d₂ ∣ x * (ξ + 1) := by
    refine ⟨t * (t + 1), Nat.eq_of_mul_eq_mul_left hd₁_pos ?_⟩
    calc
      d₁ * (x * (ξ + 1)) = (d₁ * x) * (ξ + 1) := by ring
      _ = ξ * (ξ + 1) := by rw [← hx]
      _ = k * (t * (t + 1)) := h2.symm
      _ = d₁ * (d₂ * (t * (t + 1))) := by rw [← hd₁₂, mul_assoc]
  have hcop_xd₂ : Nat.Coprime x d₂ := by
    refine Nat.coprime_of_dvd' fun p _ hpx hpd₂ ↦ ?_
    have h1 : d₁ * p ∣ ξ := hx ▸ mul_dvd_mul_left d₁ hpx
    have h2' : d₁ * p ∣ k := hd₁₂ ▸ mul_dvd_mul_left d₁ hpd₂
    exact (mul_dvd_mul_iff_left hd₁_pos.ne').mp (by simpa using Nat.dvd_gcd h1 h2')
  have hd₂_dvd : d₂ ∣ ξ + 1 := hcop_xd₂.symm.dvd_of_dvd_mul_left hdvd_prod
  set y := (ξ + 1) / d₂
  have hy : ξ + 1 = d₂ * y := (Nat.mul_div_cancel' hd₂_dvd).symm
  have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hy; omega
  have hcop : Nat.Coprime d₁ d₂ :=
    ((by simp : Nat.Coprime ξ (ξ + 1)).coprime_dvd_left hd₁_dvd_xi).coprime_dvd_right hd₂_dvd
  have hdiff : d₂ * y = d₁ * x + 1 := by rw [← hy, ← hx]
  have hprod : x * y = t * (t + 1) := by
    refine Nat.eq_of_mul_eq_mul_left hk ?_
    calc
      k * (x * y) = (d₁ * x) * (d₂ * y) := by rw [← hd₁₂]; ring
      _ = ξ * (ξ + 1) := by rw [← hx, ← hy]
      _ = k * (t * (t + 1)) := h2.symm
  exact ⟨d₁, d₂, x, y, hx_pos, hy_pos, hd₁₂, hcop, hx, hy, hdiff, hprod⟩

/-- Converse of `PaperLib.Nat.exists_coprime_factorization_of_mul_triangular_eq`: any tuple
$(d_1, d_2, x, y, t)$ satisfying $d_1 d_2 = k$, $d_2 y = d_1 x + 1$, and $x y = t(t + 1)$ yields
a solution $(t, d_1 x)$ to $k \, T(t) = T(\xi)$. -/
theorem mul_triangular_eq_of_coprime_factorization {k d₁ d₂ x y t : ℕ}
    (hk : d₁ * d₂ = k) (hdiff : d₂ * y = d₁ * x + 1) (hprod : x * y = t * (t + 1)) :
    k * triangular t = triangular (d₁ * x) := by
  refine mul_triangular_eq_of_eq ?_
  calc
    k * (t * (t + 1)) = d₁ * d₂ * (x * y) := by rw [← hk, hprod]
    _ = (d₁ * x) * (d₂ * y) := by ring
    _ = (d₁ * x) * (d₁ * x + 1) := by rw [hdiff]

/-- If nonsquare $k > 1$ admits no solution $(d_1, d_2, x, y, t)$ to $d_2 y = d_1 x + 1$ and
$x y = t(t + 1)$ with $1 < d_1 < k$ and $\gcd(d_1, d_2) = 1$, then $R_k = \{0, k - 1\}$. -/
theorem triMultipleRemainders_eq_of_no_nontrivial_divisor_sol {k : ℕ}
    (hk : 1 < k) (hnsq : ¬IsSquare k)
    (huniq : ∀ d₁ d₂ x y t : ℕ, 1 < d₁ → d₁ < k → d₁ * d₂ = k →
      Nat.Coprime d₁ d₂ → d₂ * y = d₁ * x + 1 → x * y = t * (t + 1) → False) :
    triMultipleRemainders k = {0, k - 1} := by
  ext μ
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨_, t, ξ, _, hxi, hsol, rfl⟩ := mem_triMultipleRemainders_iff.mp hμ
    obtain ⟨d₁, d₂, x, y, _, _, hd₁₂, hcop, hx, hy, hdiff, hprod⟩ :=
      exists_coprime_factorization_of_mul_triangular_eq (by omega) hxi hsol
    have hd₁_le : d₁ ≤ k := Nat.le_of_dvd (by omega) ⟨d₂, hd₁₂.symm⟩
    have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun (h0 : d₁ = 0) ↦ by
      rw [h0, zero_mul] at hd₁₂; omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases lt_or_eq_of_le hd₁_pos with hd₁_gt | rfl
    · rcases lt_or_eq_of_le hd₁_le with hd₁_lt | rfl
      · exact False.elim (huniq d₁ d₂ x y t hd₁_gt hd₁_lt hd₁₂ hcop hdiff hprod)
      · rw [hx, Nat.mul_mod_right]; exact Or.inl rfl
    · rw [one_mul] at hd₁₂
      rw [hd₁₂] at hy
      have hy_pos : 0 < y := Nat.pos_of_ne_zero fun (h0 : y = 0) ↦ by
        rw [h0, mul_zero] at hy; omega
      have hxi_eq : ξ = k * (y - 1) + (k - 1) := by
        have h1 : ξ + 1 = k * ((y - 1) + 1) := by rw [hy, Nat.sub_add_cancel hy_pos]
        rw [mul_add, mul_one] at h1
        omega
      rw [hxi_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      exact Or.inr rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl
    · exact zero_mem_triMultipleRemainders hk hnsq
    · exact sub_one_mem_triMultipleRemainders hk hnsq

/-- Cardinality $|R_k| = 2$ when nonsquare $k > 1$ has no nontrivial coprime-divisor solution. -/
theorem card_triMultipleRemainders_of_no_nontrivial_divisor_sol {k : ℕ}
    (hk : 1 < k) (hnsq : ¬IsSquare k)
    (huniq : ∀ d₁ d₂ x y t : ℕ, 1 < d₁ → d₁ < k → d₁ * d₂ = k →
      Nat.Coprime d₁ d₂ → d₂ * y = d₁ * x + 1 → x * y = t * (t + 1) → False) :
    (triMultipleRemainders k).card = 2 := by
  rw [triMultipleRemainders_eq_of_no_nontrivial_divisor_sol hk hnsq huniq,
    Finset.card_pair (by omega)]

/-- For every nonsquare prime power $k > 1$, $R_k = \{0, k - 1\}$. -/
theorem triMultipleRemainders_eq_of_isPrimePow {k : ℕ}
    (hk : 1 < k) (hpp : IsPrimePow k) (hnsq : ¬IsSquare k) :
    triMultipleRemainders k = {0, k - 1} := by
  refine triMultipleRemainders_eq_of_no_nontrivial_divisor_sol hk hnsq ?_
  intro d₁ d₂ _ _ _ hd₁_gt hd₁_lt hd₁₂ hcop _ _
  rcases hpp with ⟨p, e, hp_prime, _, rfl⟩
  have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  obtain ⟨q₁, hq₁, hq₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : d₁ ≠ 1)
  have hq₁_eq : q₁ = p := (Nat.prime_dvd_prime_iff_eq hq₁ hp).mp
    (hq₁.dvd_of_dvd_pow (hd₁₂ ▸ dvd_mul_of_dvd_left hq₁_dvd d₂))
  have hd₂_ne : d₂ ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hd₁₂; exact hd₁_lt.ne hd₁₂
  obtain ⟨q₂, hq₂, hq₂_dvd⟩ := Nat.exists_prime_and_dvd hd₂_ne
  have hq₂_eq : q₂ = p := (Nat.prime_dvd_prime_iff_eq hq₂ hp).mp
    (hq₂.dvd_of_dvd_pow (hd₁₂ ▸ dvd_mul_of_dvd_right hq₂_dvd d₁))
  have hp_dvd_gcd : p ∣ Nat.gcd d₁ d₂ := Nat.dvd_gcd (hq₁_eq ▸ hq₁_dvd) (hq₂_eq ▸ hq₂_dvd)
  rw [hcop] at hp_dvd_gcd
  exact hp.not_dvd_one hp_dvd_gcd

/-- For every nonsquare prime power $k > 1$, $|R_k| = 2$. -/
theorem card_triMultipleRemainders_of_isPrimePow {k : ℕ}
    (hk : 1 < k) (hpp : IsPrimePow k) (hnsq : ¬IsSquare k) :
    (triMultipleRemainders k).card = 2 := by
  rw [triMultipleRemainders_eq_of_isPrimePow hk hpp hnsq, Finset.card_pair (by omega)]

/-- No prime number is a square. -/
theorem not_isSquare_of_prime {p : ℕ} (hp : p.Prime) : ¬IsSquare p := by
  rintro ⟨m, hm⟩
  rcases hp.eq_one_or_self_of_dvd m ⟨m, hm⟩ with hm1 | hmp
  · rw [hm1, mul_one] at hm; exact hp.ne_one hm
  · rw [← hmp] at hm; have h1 : 1 < p := hp.one_lt; nlinarith

/-- For every prime $p$, $R_p = \{0, p - 1\}$. -/
theorem triMultipleRemainders_eq_of_prime {p : ℕ} (hp : p.Prime) :
    triMultipleRemainders p = {0, p - 1} :=
  triMultipleRemainders_eq_of_isPrimePow hp.one_lt hp.isPrimePow (not_isSquare_of_prime hp)

/-- For every prime $p$, $|R_p| = 2$. -/
theorem card_triMultipleRemainders_of_prime {p : ℕ} (hp : p.Prime) :
    (triMultipleRemainders p).card = 2 :=
  card_triMultipleRemainders_of_isPrimePow hp.one_lt hp.isPrimePow (not_isSquare_of_prime hp)

/-- Every odd prime power $p^{2m + 1}$ is nonsquare. -/
theorem not_isSquare_prime_pow_odd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ¬IsSquare (p ^ (2 * m + 1)) := by
  rintro ⟨u, hu⟩
  induction m generalizing u with
  | zero =>
    have hu1 : u * u = p := by simpa using hu.symm
    obtain ⟨w, hw⟩ := (hp.dvd_mul.mp ⟨1, by rw [hu1, mul_one]⟩).elim id id
    have h1 : p * 1 = p * (p * (w * w)) := by
      calc
        p * 1 = u * u := by rw [mul_one, hu1]
        _ = p * (p * (w * w)) := by rw [hw]; ring
    exact hp.not_dvd_one ⟨w * w, Nat.eq_of_mul_eq_mul_left hp.pos h1⟩
  | succ m ih =>
    have hpow : p ^ (2 * (m + 1) + 1) = p * (p * p ^ (2 * m + 1)) := by ring
    have hu1 : u * u = p * (p * p ^ (2 * m + 1)) := by rw [← hu, hpow]
    obtain ⟨w, hw⟩ := (hp.dvd_mul.mp ⟨p * p ^ (2 * m + 1), hu1⟩).elim id id
    have h1 : (p * p) * p ^ (2 * m + 1) = (p * p) * (w * w) := by
      calc
        (p * p) * p ^ (2 * m + 1) = u * u := by rw [mul_assoc, ← hu1]
        _ = (p * p) * (w * w) := by rw [hw]; ring
    exact ih w (Nat.eq_of_mul_eq_mul_left (mul_pos hp.pos hp.pos) h1)

/-- For every prime $p$ and odd exponent $2m + 1$, $R_{p^{2m+1}} = \{0, p^{2m+1} - 1\}$. -/
theorem triMultipleRemainders_prime_pow_odd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    triMultipleRemainders (p ^ (2 * m + 1)) = {0, p ^ (2 * m + 1) - 1} := by
  have hk : 1 < p ^ (2 * m + 1) := one_lt_pow₀ hp.one_lt (by omega)
  exact triMultipleRemainders_eq_of_isPrimePow hk (hp.isPrimePow.pow (by omega))
    (not_isSquare_prime_pow_odd hp m)

/-- For every prime $p$ and odd exponent $2m + 1$, $|R_{p^{2m+1}}| = 2$. -/
theorem card_triMultipleRemainders_prime_pow_odd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (triMultipleRemainders (p ^ (2 * m + 1))).card = 2 := by
  have hk : 1 < p ^ (2 * m + 1) := one_lt_pow₀ hp.one_lt (by omega)
  rw [triMultipleRemainders_prime_pow_odd hp m, Finset.card_pair (by omega)]

end CoprimeDivisorClassification

section QuadraticFamilies

/-- For every $s > 0$, $s^2 + 1$ is nonsquare. -/
theorem not_isSquare_sq_add_one {s : ℕ} (hs : 0 < s) : ¬IsSquare (s ^ 2 + 1) := by
  rintro ⟨m, hm⟩
  have hlt1 := lt_of_mul_self_lt (by nlinarith : s * s < m * m)
  have hlt2 := lt_of_mul_self_lt (by nlinarith : m * m < (s + 1) * (s + 1))
  omega

/-- For every $s > 1$, $s^2 - 1$ is nonsquare. -/
theorem not_isSquare_sq_sub_one {s : ℕ} (hs : 1 < s) : ¬IsSquare (s ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rintro ⟨m, hm⟩
  have hsq : (2 + k) ^ 2 - 1 = k ^ 2 + 4 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  rw [hsq] at hm
  have hlt1 := lt_of_mul_self_lt (by nlinarith : (1 + k) * (1 + k) < m * m)
  have hlt2 := lt_of_mul_self_lt (by nlinarith : m * m < (2 + k) * (2 + k))
  omega

/-- For every $s > 2$, $s^2 - 2$ is nonsquare. -/
theorem not_isSquare_sq_sub_two {s : ℕ} (hs : 2 < s) : ¬IsSquare (s ^ 2 - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rintro ⟨m, hm⟩
  have hsq : (3 + k) ^ 2 - 2 = k ^ 2 + 6 * k + 7 := Nat.sub_eq_of_eq_add (by ring)
  rw [hsq] at hm
  have hlt1 := lt_of_mul_self_lt (by nlinarith : (2 + k) * (2 + k) < m * m)
  have hlt2 := lt_of_mul_self_lt (by nlinarith : m * m < (3 + k) * (3 + k))
  omega

/-- Parametric identity $(s^2 + 1) \, T(s(s - 1)) = T((s^2 + 1)(s - 1))$ for $s \ge 1$. -/
theorem mul_triangular_eq_sq_add_one_left {s : ℕ} (hs : 1 ≤ s) :
    (s ^ 2 + 1) * triangular (s * (s - 1)) = triangular ((s ^ 2 + 1) * (s - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  exact mul_triangular_eq_of_eq (by ring)

/-- Parametric identity $(s^2 + 1) \, T(s(s + 1)) = T((s^2 + 1)(s + 1) - 1)$. -/
theorem mul_triangular_eq_sq_add_one_right (s : ℕ) :
    (s ^ 2 + 1) * triangular (s * (s + 1)) = triangular ((s ^ 2 + 1) * (s + 1) - 1) := by
  rw [Nat.sub_eq_of_eq_add (by ring : (s ^ 2 + 1) * (s + 1) = (s ^ 3 + s ^ 2 + s) + 1)]
  exact mul_triangular_eq_of_eq (by ring)

/-- Parametric identity $(s^2 - 1) \, T((s - 1)s - 1) = T((s^2 - 1)(s - 1) - 1)$ for $s \ge 2$. -/
theorem mul_triangular_eq_sq_sub_one_left {s : ℕ} (hs : 2 ≤ s) :
    (s ^ 2 - 1) * triangular ((s - 1) * s - 1) = triangular ((s ^ 2 - 1) * (s - 1) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h0 : 2 + k - 1 = 1 + k := Nat.sub_eq_of_eq_add (by ring)
  have h1 : (2 + k) ^ 2 - 1 = k ^ 2 + 4 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  have h2 : (1 + k) * (2 + k) - 1 = k ^ 2 + 3 * k + 1 := Nat.sub_eq_of_eq_add (by ring)
  have h3 : (k ^ 2 + 4 * k + 3) * (1 + k) - 1 = k ^ 3 + 5 * k ^ 2 + 7 * k + 2 :=
    Nat.sub_eq_of_eq_add (by ring)
  rw [h0, h1, h2, h3]
  exact mul_triangular_eq_of_eq (by ring)

/-- Parametric identity $(s^2 - 1) \, T((s - 1)(s + 2) + 1) = T((s^2 - 1)(s + 1))$ for $s \ge 1$. -/
theorem mul_triangular_eq_sq_sub_one_right {s : ℕ} (hs : 1 ≤ s) :
    (s ^ 2 - 1) * triangular ((s - 1) * (s + 2) + 1) = triangular ((s ^ 2 - 1) * (s + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.sub_eq_of_eq_add (by ring : (1 + k) ^ 2 = (k ^ 2 + 2 * k) + 1), Nat.add_sub_cancel_left]
  exact mul_triangular_eq_of_eq (by ring)

/-- Parametric identity
$(s^2 - 2) \, T\big(\frac{(s - 2)(s + 1)}{2}\big) = T\big(\frac{(s^2 - 2)(s - 1)}{2} - 1\big)$
for odd $s \ge 3$. -/
theorem mul_triangular_eq_sq_sub_two_left {s : ℕ} (hs : 3 ≤ s) (hodd : Odd s) :
    (s ^ 2 - 2) * triangular (((s - 2) * (s + 1)) / 2) =
      triangular (((s ^ 2 - 2) * (s - 1)) / 2 - 1) := by
  rcases hodd with ⟨m, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  have hs2 : (2 * (1 + k) + 1) ^ 2 - 2 = 4 * k ^ 2 + 12 * k + 7 :=
    Nat.sub_eq_of_eq_add (by ring)
  have h1 : (2 * (1 + k) + 1 - 2) * (2 * (1 + k) + 1 + 1) = 2 * ((2 * k + 1) * (k + 2)) := by
    rw [Nat.sub_eq_of_eq_add (by ring : 2 * (1 + k) + 1 = (2 * k + 1) + 2)]; ring
  have h2 : ((2 * (1 + k) + 1) ^ 2 - 2) * (2 * (1 + k) + 1 - 1) =
      2 * ((4 * k ^ 2 + 12 * k + 7) * (k + 1)) := by
    rw [hs2, Nat.sub_eq_of_eq_add (by ring : 2 * (1 + k) + 1 = 2 * (k + 1) + 1)]; ring
  rw [h1, h2, hs2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  rw [Nat.sub_eq_of_eq_add
    (by ring : (4 * k ^ 2 + 12 * k + 7) * (k + 1) = (4 * k ^ 3 + 16 * k ^ 2 + 19 * k + 6) + 1)]
  exact mul_triangular_eq_of_eq (by ring)

/-- Parametric identity
$(s^2 - 2) \, T\big(\frac{s(s + 1)}{2} - 1\big) = T\big(\frac{(s^2 - 2)(s + 1)}{2}\big)$
for odd $s \ge 3$. -/
theorem mul_triangular_eq_sq_sub_two_right {s : ℕ} (hs : 3 ≤ s) (hodd : Odd s) :
    (s ^ 2 - 2) * triangular ((s * (s + 1)) / 2 - 1) =
      triangular (((s ^ 2 - 2) * (s + 1)) / 2) := by
  rcases hodd with ⟨m, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  have hs2 : (2 * (1 + k) + 1) ^ 2 - 2 = 4 * k ^ 2 + 12 * k + 7 :=
    Nat.sub_eq_of_eq_add (by ring)
  have h1 : (2 * (1 + k) + 1) * (2 * (1 + k) + 1 + 1) = 2 * ((2 * k + 3) * (k + 2)) := by ring
  have h2 : ((2 * (1 + k) + 1) ^ 2 - 2) * (2 * (1 + k) + 1 + 1) =
      2 * ((4 * k ^ 2 + 12 * k + 7) * (k + 2)) := by rw [hs2]; ring
  rw [h1, h2, hs2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
  rw [Nat.sub_eq_of_eq_add (by ring : (2 * k + 3) * (k + 2) = (2 * k ^ 2 + 7 * k + 5) + 1)]
  exact mul_triangular_eq_of_eq (by ring)

/-- Counterexample in the $s^2 + 1$ family ($s = 12$, $k = 145$):
$R_{145} = \{0, 29, 115, 144\}$. -/
theorem triMultipleRemainders_145 : triMultipleRemainders 145 = {0, 29, 115, 144} := by
  ext μ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlt : μ < 145 := lt_of_mem_triMultipleRemainders hμ
    have hdvd : 145 ∣ μ * (μ + 1) := dvd_mul_add_one_of_mem_triMultipleRemainders hμ
    have h29 : 29 ∣ μ * (μ + 1) := dvd_trans (by decide : 29 ∣ 145) hdvd
    rcases (by decide : Nat.Prime 29).dvd_mul.mp h29 with ⟨k, rfl⟩ | ⟨k, hk⟩
    · have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk5 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      all_goals exact absurd hdvd (by decide)
    · have hk5 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk5 with rfl | rfl | rfl | rfl | rfl
      · have hμ28 : μ = 28 := by omega
        subst hμ28; exact absurd hdvd (by decide)
      · have hμ57 : μ = 57 := by omega
        subst hμ57; exact absurd hdvd (by decide)
      · have hμ86 : μ = 86 := by omega
        subst hμ86; exact absurd hdvd (by decide)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rcases hμ with rfl | rfl | rfl | rfl
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 145 * (132 * 133) = 1595 * 1596))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 145 * (2 * 3) = 29 * 30))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 145 * (8378 * 8379) = 100890 * 100891))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 145 * (156 * 157) = 1884 * 1885))

/-- Cardinality $|R_{145}| = 4$ ($145 = 12^2 + 1$). -/
theorem card_triMultipleRemainders_145 : (triMultipleRemainders 145).card = 4 := by
  rw [triMultipleRemainders_145]; decide

/-- Counterexample in the $s^2 - 1$ family ($s = 11$, $k = 120$): $|R_{120}| \ge 4$. -/
theorem four_le_card_triMultipleRemainders_120 : 4 ≤ (triMultipleRemainders 120).card := by
  classical
  have hsub : ({0, 15, 104, 119} : Finset ℕ) ⊆ triMultipleRemainders 120 := by
    intro μ hμ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
    rcases hμ with rfl | rfl | rfl | rfl
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 120 * (131 * 132) = 1440 * 1441))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 120 * (1 * 2) = 15 * 16))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 120 * (20 * 21) = 224 * 225))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 120 * (109 * 110) = 1199 * 1200))
  exact (by decide : ({0, 15, 104, 119} : Finset ℕ).card = 4) ▸ Finset.card_le_card hsub

/-- Counterexample in the $s^2 - 2$ family ($s = 17$, $k = 287$):
$R_{287} = \{0, 41, 245, 286\}$. -/
theorem triMultipleRemainders_287 : triMultipleRemainders 287 = {0, 41, 245, 286} := by
  ext μ
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlt : μ < 287 := lt_of_mem_triMultipleRemainders hμ
    have hdvd : 287 ∣ μ * (μ + 1) := dvd_mul_add_one_of_mem_triMultipleRemainders hμ
    have h41 : 41 ∣ μ * (μ + 1) := dvd_trans (by decide : 41 ∣ 287) hdvd
    rcases (by decide : Nat.Prime 41).dvd_mul.mp h41 with ⟨k, rfl⟩ | ⟨k, hk⟩
    · have hk7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      all_goals exact absurd hdvd (by decide)
    · have hk7 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hk7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hμ40 : μ = 40 := by omega
        subst hμ40; exact absurd hdvd (by decide)
      · have hμ81 : μ = 81 := by omega
        subst hμ81; exact absurd hdvd (by decide)
      · have hμ122 : μ = 122 := by omega
        subst hμ122; exact absurd hdvd (by decide)
      · have hμ163 : μ = 163 := by omega
        subst hμ163; exact absurd hdvd (by decide)
      · have hμ204 : μ = 204 := by omega
        subst hμ204; exact absurd hdvd (by decide)
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · rcases hμ with rfl | rfl | rfl | rfl
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 287 * (152 * 153) = 2583 * 2584))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 287 * (2 * 3) = 41 * 42))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 287 * (14 * 15) = 245 * 246))
    · exact mem_triMultipleRemainders_of_mul_triangular_eq
        (by decide) (by decide) (by decide)
        (mul_triangular_eq_of_eq (by norm_num : 287 * (135 * 136) = 2295 * 2296))

/-- Cardinality $|R_{287}| = 4$ ($287 = 17^2 - 2$). -/
theorem card_triMultipleRemainders_287 : (triMultipleRemainders 287).card = 4 := by
  rw [triMultipleRemainders_287]; decide

end QuadraticFamilies

section TwiceTriangular

/-- For every $n > 0$, $n(n + 1) = 2 T(n)$ is nonsquare. -/
theorem not_isSquare_mul_succ {n : ℕ} (hn : 0 < n) : ¬IsSquare (n * (n + 1)) := by
  rintro ⟨m, hm⟩
  have hlt1 := lt_of_mul_self_lt (by nlinarith : n * n < m * m)
  have hlt2 := lt_of_mul_self_lt (by nlinarith : m * m < (n + 1) * (n + 1))
  omega

/-- Twice-triangular middle identity $n(n + 1) \, T(n - 1) = T(n^2 - 1)$ for $n \ge 1$. -/
theorem mul_triangular_twice_triangular_middle {n : ℕ} (hn : 1 ≤ n) :
    (n * (n + 1)) * triangular (n - 1) = triangular (n ^ 2 - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, Nat.sub_eq_of_eq_add (by ring : (1 + k) ^ 2 = (k ^ 2 + 2 * k) + 1)]
  exact mul_triangular_eq_of_eq (by ring)

/-- Residue $(n^2 - 1) \bmod n(n + 1) = n^2 - 1$ for $n \ge 1$. -/
theorem mod_twice_triangular_middle {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 - 1) % (n * (n + 1)) = n ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.sub_eq_of_eq_add (by ring : (1 + k) ^ 2 = (k ^ 2 + 2 * k) + 1)]
  exact Nat.mod_eq_of_lt (by nlinarith)

/-- Twice-triangular upper identity $n(n + 1) \, T(n + 1) = T(n^2 + 2n)$. -/
theorem mul_triangular_twice_triangular_upper (n : ℕ) :
    (n * (n + 1)) * triangular (n + 1) = triangular (n ^ 2 + 2 * n) :=
  mul_triangular_eq_of_eq (by ring)

/-- Residue $(n^2 + 2n) \bmod n(n + 1) = n$ for $n > 0$. -/
theorem mod_twice_triangular_upper {n : ℕ} (hn : 0 < n) :
    (n ^ 2 + 2 * n) % (n * (n + 1)) = n := by
  rw [(by ring : n ^ 2 + 2 * n = n + n * (n + 1)), Nat.add_mod_right,
    Nat.mod_eq_of_lt (by nlinarith)]

/-- For every $n > 0$, $\{0, n, n^2 - 1, n(n + 1) - 1\} \subseteq R_{n(n+1)}$. -/
theorem twice_triangular_remainders_subset {n : ℕ} (hn : 0 < n) :
    {0, n, n ^ 2 - 1, n * (n + 1) - 1} ⊆ triMultipleRemainders (n * (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk : 1 < (1 + k) * (1 + k + 1) := by nlinarith
  have hnsq : ¬IsSquare ((1 + k) * (1 + k + 1)) := not_isSquare_mul_succ hn
  have hn_mem : 1 + k ∈ triMultipleRemainders ((1 + k) * (1 + k + 1)) := by
    have hmem := mem_triMultipleRemainders_of_mul_triangular_eq (k := (1 + k) * (1 + k + 1))
      (by omega) (by omega) (by positivity) (mul_triangular_twice_triangular_upper (1 + k))
    rwa [mod_twice_triangular_upper hn] at hmem
  intro μ hμ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact zero_mem_triMultipleRemainders hk hnsq
  · exact hn_mem
  · have h1 : (1 + k) ^ 2 - 1 = k ^ 2 + 2 * k := Nat.sub_eq_of_eq_add (by ring)
    have h2 : (1 + k) * (1 + k + 1) - 1 = k ^ 2 + 3 * k + 1 := Nat.sub_eq_of_eq_add (by ring)
    have h3 : k ^ 2 + 3 * k + 1 - (1 + k) = k ^ 2 + 2 * k := Nat.sub_eq_of_eq_add (by ring)
    have hsub := sub_one_sub_mem_triMultipleRemainders hk hnsq hn_mem
    rwa [h2, h3, ← h1] at hsub
  · exact sub_one_mem_triMultipleRemainders hk hnsq

/-- For every $n \ge 2$, $|R_{n(n+1)}| \ge 4$. -/
theorem four_le_card_triMultipleRemainders_twice_triangular {n : ℕ} (hn : 2 ≤ n) :
    4 ≤ (triMultipleRemainders (n * (n + 1))).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (2 + k) ^ 2 - 1 = k ^ 2 + 4 * k + 3 := Nat.sub_eq_of_eq_add (by ring)
  have h2 : (2 + k) * (2 + k + 1) - 1 = k ^ 2 + 5 * k + 5 := Nat.sub_eq_of_eq_add (by ring)
  have hcard : ({0, 2 + k, (2 + k) ^ 2 - 1, (2 + k) * (2 + k + 1) - 1} : Finset ℕ).card = 4 := by
    rw [h1, h2]
    exact card_four_eq_of_lt (by omega) (by omega) (by nlinarith) (by nlinarith) (by nlinarith)
  exact hcard ▸ Finset.card_le_card (twice_triangular_remainders_subset (by omega))

end TwiceTriangular

section FactorCongruences

private lemma coprime_two_mul_add_one_mul (m : ℕ) :
    Nat.Coprime (2 * m + 1) (m * (m + 1)) := by
  refine Nat.Coprime.mul_right ?_ ?_ <;> refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
  · have h1 : p ∣ (2 * m + 1) - 2 * m := Nat.dvd_sub hp1 (dvd_mul_of_dvd_right hp2 2)
    simpa using h1
  · have h1 : p ∣ 2 * (m + 1) - (2 * m + 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hp2 2) hp1
    have heq : 2 * (m + 1) - (2 * m + 1) = 1 := by omega
    rwa [heq] at h1

private lemma coprime_two_mul_sub_one_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.Coprime (2 * m - 1) (m * (m - 1)) := by
  refine Nat.Coprime.mul_right ?_ ?_ <;> refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
  · have h1 : p ∣ 2 * m - (2 * m - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hp2 2) hp1
    have heq : 2 * m - (2 * m - 1) = 1 := by omega
    rwa [heq] at h1
  · have h1 : p ∣ (2 * m - 1) - 2 * (m - 1) := Nat.dvd_sub hp1 (dvd_mul_of_dvd_right hp2 2)
    have heq : (2 * m - 1) - 2 * (m - 1) = 1 := by omega
    rwa [heq] at h1

/-- Necessary divisibility $2n \mid m(m f + 1)$ when $(n f) \, T(t) = T(m f)$ with $f \ge 1$. -/
theorem dvd_of_mul_eq_of_mul_triangular_eq {n f m t ξ : ℕ} (hf : 1 ≤ f)
    (hsol : (n * f) * triangular t = triangular ξ) (hxi : ξ = m * f) :
    2 * n ∣ m * (m * f + 1) := by
  refine ⟨triangular t, Nat.eq_of_mul_eq_mul_left hf ?_⟩
  have h2 := mul_succ_eq_of_mul_triangular_eq hsol
  rw [hxi] at h2
  calc
    f * (m * (m * f + 1)) = (m * f) * (m * f + 1) := by ring
    _ = (n * f) * (t * (t + 1)) := h2.symm
    _ = (n * f) * (2 * triangular t) := by rw [two_mul_triangular]
    _ = f * (2 * n * triangular t) := by ring

/-- Necessary divisibility $2n \mid m(m f - 1)$ when $(n f) \, T(t) = T(m f - 1)$ with $f \ge 1$. -/
theorem dvd_of_mul_sub_one_eq_of_mul_triangular_eq {n f m t ξ : ℕ} (hf : 1 ≤ f)
    (hsol : (n * f) * triangular t = triangular ξ) (hxi : ξ + 1 = m * f) :
    2 * n ∣ m * (m * f - 1) := by
  refine ⟨triangular t, Nat.eq_of_mul_eq_mul_left hf ?_⟩
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m * f)
  have hxiu : ξ = u := by omega
  have hsub : m * f - 1 = u := by omega
  have h2 := mul_succ_eq_of_mul_triangular_eq hsol
  rw [hxiu] at h2
  rw [hsub]
  calc
    f * (m * u) = (m * f) * u := by ring
    _ = u * (u + 1) := by rw [hu]; ring
    _ = (n * f) * (t * (t + 1)) := h2.symm
    _ = (n * f) * (2 * triangular t) := by rw [two_mul_triangular]
    _ = f * (2 * n * triangular t) := by ring

/-- Necessary divisibility $n \mid m(m f + 1)$ when $(n f) \, T(t) = T(\xi)$ and
$\xi \bmod (n f) = m f$ with $f \ge 1$. -/
theorem dvd_of_mod_eq_mul_of_mul_triangular_eq {n f m t ξ : ℕ} (hf : 1 ≤ f)
    (hsol : (n * f) * triangular t = triangular ξ) (hmod : ξ % (n * f) = m * f) :
    n ∣ m * (m * f + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, Nat.mod_zero] at hmod
    rw [zero_mul, zero_mul, eq_comm, triangular_eq_zero_iff] at hsol
    rw [hsol] at hmod
    rcases mul_eq_zero.mp hmod.symm with rfl | rfl
    · simp
    · omega
  · set q := ξ / (n * f)
    have hdiv : ξ = n * f * q + m * f := by rw [← hmod, Nat.div_add_mod]
    have h2 := mul_succ_eq_of_mul_triangular_eq hsol
    rw [hdiv] at h2
    have hf_ne : (f : ℤ) ≠ 0 := by omega
    have h2z : (f : ℤ) * ((m : ℤ) * ((m : ℤ) * (f : ℤ) + 1)) =
        (f : ℤ) * ((n : ℤ) * ((t : ℤ) * ((t : ℤ) + 1) -
          (q : ℤ) * (2 * (f : ℤ) * (m : ℤ) + (f : ℤ) * (n : ℤ) * (q : ℤ) + 1))) := by
      have h2' : ((n * f * (t * (t + 1)) : ℕ) : ℤ) =
          (((n * f * q + m * f) * (n * f * q + m * f + 1) : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h2' ⊢
      linear_combination -h2'
    exact Int.natCast_dvd_natCast.mp ⟨_, mul_left_cancel₀ hf_ne h2z⟩

/-- Necessary divisibility $n \mid m(m f - 1)$ when $(n f) \, T(t) = T(\xi)$ and
$\xi \bmod (n f) = m f - 1$ with $m, f \ge 1$. -/
theorem dvd_of_mod_eq_mul_sub_one_of_mul_triangular_eq {n f m t ξ : ℕ}
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hsol : (n * f) * triangular t = triangular ξ)
    (hmod : ξ % (n * f) = m * f - 1) : n ∣ m * (m * f - 1) := by
  have hmf : 1 ≤ m * f := Nat.mul_pos hm hf
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_mul, Nat.mod_zero] at hmod
    rw [zero_mul, zero_mul, eq_comm, triangular_eq_zero_iff] at hsol
    rw [hsol] at hmod
    have hmf1 : m * f = 1 := by omega
    rw [hmf1, Nat.sub_self, mul_zero]
  · set q := ξ / (n * f)
    have hdiv_nat : ξ = n * f * q + (m * f - 1) := by rw [← hmod, Nat.div_add_mod]
    have hdiv : (ξ : ℤ) = (n : ℤ) * (f : ℤ) * (q : ℤ) + ((m : ℤ) * (f : ℤ) - 1) := by
      zify [hmf] at hdiv_nat; exact hdiv_nat
    have h2 : (n : ℤ) * (f : ℤ) * ((t : ℤ) * ((t : ℤ) + 1)) = (ξ : ℤ) * ((ξ : ℤ) + 1) := by
      exact_mod_cast mul_succ_eq_of_mul_triangular_eq hsol
    rw [hdiv] at h2
    have hf_ne : (f : ℤ) ≠ 0 := by omega
    have h2z : (f : ℤ) * ((m : ℤ) * ((m : ℤ) * (f : ℤ) - 1)) =
        (f : ℤ) * ((n : ℤ) * ((t : ℤ) * ((t : ℤ) + 1) -
          (q : ℤ) * (2 * (m : ℤ) * (f : ℤ) + (n : ℤ) * (f : ℤ) * (q : ℤ) - 1))) := by
      linear_combination -h2
    have hdvd_z : (n : ℤ) ∣ (((m * (m * f - 1) : ℕ) : ℤ)) := by
      zify [hmf]; exact ⟨_, mul_left_cancel₀ hf_ne h2z⟩
    exact Int.natCast_dvd_natCast.mp hdvd_z

/-- Modular reduction $n \mid m(m \nu + 1)$ for any $\nu \equiv f \pmod{n}$ when
$(n f) \, T(t) = T(\xi)$ and $\xi \bmod (n f) = m f$ with $f \ge 1$. -/
theorem dvd_mod_of_mod_eq_mul_of_mul_triangular_eq {n f m t ξ ν : ℕ} (hf : 1 ≤ f)
    (hsol : (n * f) * triangular t = triangular ξ) (hmod : ξ % (n * f) = m * f)
    (hnu : f ≡ ν [MOD n]) : n ∣ m * (m * ν + 1) := by
  have hdvd := dvd_of_mod_eq_mul_of_mul_triangular_eq hf hsol hmod
  have hcong : m * (m * f + 1) ≡ m * (m * ν + 1) [MOD n] :=
    Nat.ModEq.mul_left m ((Nat.ModEq.mul_left m hnu).add_right 1)
  rw [Nat.dvd_iff_mod_eq_zero, ← hcong]
  exact Nat.dvd_iff_mod_eq_zero.mp hdvd

/-- Integer modular reduction `(n : ℤ) ∣ m(m ν - 1)` for any $\nu \equiv f \pmod{n}$ when
$(n f) \, T(t) = T(\xi)$ and $\xi \bmod (n f) = m f - 1$ with $m, f \ge 1$. -/
theorem int_dvd_mod_of_mod_eq_mul_sub_one_of_mul_triangular_eq {n f m t ξ ν : ℕ}
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hsol : (n * f) * triangular t = triangular ξ)
    (hmod : ξ % (n * f) = m * f - 1) (hnu : f ≡ ν [MOD n]) :
    (n : ℤ) ∣ (m : ℤ) * ((m : ℤ) * (ν : ℤ) - 1) := by
  have hdvd := dvd_of_mod_eq_mul_sub_one_of_mul_triangular_eq hm hf hsol hmod
  have hmf : 1 ≤ m * f := Nat.mul_pos hm hf
  have h1 : (f : ℤ) = (n : ℤ) * ((f / n : ℕ) : ℤ) + ((f % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod f n).symm
  have h2 : (ν : ℤ) = (n : ℤ) * ((ν / n : ℕ) : ℤ) + ((ν % n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod ν n).symm
  rw [show f % n = ν % n from hnu] at h1
  have hdiff : (ν : ℤ) - (f : ℤ) = (n : ℤ) * (((ν / n : ℕ) : ℤ) - ((f / n : ℕ) : ℤ)) := by
    linear_combination h2 - h1
  have hdiv : (m : ℤ) * ((m : ℤ) * (ν : ℤ) - 1) = ((m * (m * f - 1) : ℕ) : ℤ) +
      (n : ℤ) * ((m : ℤ) ^ 2 * (((ν / n : ℕ) : ℤ) - ((f / n : ℕ) : ℤ))) := by
    zify [hmf] at hdiff ⊢
    linear_combination (m : ℤ) ^ 2 * hdiff
  rw [hdiv]
  exact dvd_add (Int.natCast_dvd_natCast.mpr hdvd) ⟨_, rfl⟩

/-- Modular reduction $n \mid m(m \nu - 1)$ for any $\nu \ge 1$ with $\nu \equiv f \pmod{n}$ when
$(n f) \, T(t) = T(\xi)$ and $\xi \bmod (n f) = m f - 1$ with $m, f \ge 1$. -/
theorem dvd_mod_of_mod_eq_mul_sub_one_of_mul_triangular_eq {n f m t ξ ν : ℕ}
    (hm : 1 ≤ m) (hf : 1 ≤ f) (hν : 1 ≤ ν) (hsol : (n * f) * triangular t = triangular ξ)
    (hmod : ξ % (n * f) = m * f - 1) (hnu : f ≡ ν [MOD n]) : n ∣ m * (m * ν - 1) := by
  have hmν : 1 ≤ m * ν := Nat.mul_pos hm hν
  have hdvd_z := int_dvd_mod_of_mod_eq_mul_sub_one_of_mul_triangular_eq hm hf hsol hmod hnu
  have hcast : ((m * (m * ν - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) * (ν : ℤ) - 1) := by
    zify [hmν]
  exact Int.natCast_dvd_natCast.mp (hcast ▸ hdvd_z)

/-- Sufficient triangular-quotient criterion (sign $+$): if $m(m f + 1) = 2 n \, T(t)$ with
$1 < n$, $0 < f$, $0 < m < n$, $0 < t$, and $n f$ nonsquare, then
$\{0, m f, (n - m) f - 1, n f - 1\} \subseteq R_{n f}$. -/
theorem subset_triMultipleRemainders_of_triangular_quot_add {n f m t : ℕ}
    (hn : 1 < n) (hf : 0 < f) (hm : 0 < m) (hmn : m < n) (ht : 0 < t)
    (hnsq : ¬IsSquare (n * f)) (hq : m * (m * f + 1) = 2 * n * triangular t) :
    {0, m * f, (n - m) * f - 1, n * f - 1} ⊆ triMultipleRemainders (n * f) := by
  have hk : 1 < n * f := by nlinarith
  have hsol : (n * f) * triangular t = triangular (m * f) := by
    refine mul_triangular_eq_of_eq ?_
    calc
      (n * f) * (t * (t + 1)) = (n * f) * (2 * triangular t) := by rw [two_mul_triangular]
      _ = f * (2 * n * triangular t) := by ring
      _ = f * (m * (m * f + 1)) := by rw [hq]
      _ = (m * f) * (m * f + 1) := by ring
  have hmod : (m * f) % (n * f) = m * f := Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hmn hf)
  have hmf_mem : m * f ∈ triMultipleRemainders (n * f) :=
    hmod ▸ mem_triMultipleRemainders_of_mul_triangular_eq (by omega) ht (Nat.mul_pos hm hf) hsol
  intro μ hμ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact zero_mem_triMultipleRemainders hk hnsq
  · exact hmf_mem
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
    have hcomp : n * f - 1 - m * f = (n - m) * f - 1 := by
      rw [hd, Nat.add_sub_cancel_left, add_mul]; omega
    exact hcomp ▸ sub_one_sub_mem_triMultipleRemainders hk hnsq hmf_mem
  · exact sub_one_mem_triMultipleRemainders hk hnsq

/-- Cardinality bound $|R_{n f}| \ge 4$ in the sign-$+$ triangular-quotient case when
$m f + 1 < n f$. -/
theorem four_le_card_triMultipleRemainders_of_triangular_quot_add {n f m t : ℕ}
    (hn : 1 < n) (hf : 0 < f) (hm : 0 < m) (hmn : m < n) (ht : 0 < t)
    (hxi_lt : m * f + 1 < n * f) (hnsq : ¬IsSquare (n * f))
    (hq : m * (m * f + 1) = 2 * n * triangular t) :
    4 ≤ (triMultipleRemainders (n * f)).card := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
  have hmul : n * f = m * f + d * f := by rw [hd, add_mul]
  have hmf_pos : 0 < m * f := Nat.mul_pos hm hf
  have hne : m * f ≠ d * f - 1 := by
    intro heq
    have hmd : m < d := Nat.lt_of_mul_lt_mul_right (by omega : m * f < d * f)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmd.le
    have hkf : k * f = 1 := by rw [hk, add_mul] at heq; omega
    have hf1 : f = 1 := Nat.eq_one_of_mul_eq_one_left hkf
    have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkf
    subst hf1 hk1
    have hn_eq2 : n = 2 * m + 1 := by omega
    rw [hn_eq2] at hq
    simp only [mul_one] at hq
    have hdvd1 : 2 * m + 1 ∣ m * (m + 1) := ⟨2 * triangular t, by rw [hq]; ring⟩
    have hgcd : 2 * m + 1 ∣ Nat.gcd (2 * m + 1) (m * (m + 1)) := Nat.dvd_gcd dvd_rfl hdvd1
    rw [(coprime_two_mul_add_one_mul m).gcd_eq_one] at hgcd
    have hle := Nat.le_of_dvd (by decide) hgcd
    omega
  have hsub_eq : (n - m) * f - 1 = d * f - 1 := by rw [hd, Nat.add_sub_cancel_left]
  have hcard : ({0, m * f, (n - m) * f - 1, n * f - 1} : Finset ℕ).card = 4 := by
    rw [hsub_eq]
    exact card_four_eq_of_lt hmf_pos (by omega) (by omega) (by omega) hne
  exact hcard ▸ Finset.card_le_card
    (subset_triMultipleRemainders_of_triangular_quot_add hn hf hm hmn ht hnsq hq)

/-- Sufficient triangular-quotient criterion (sign $-$): if $m(m f - 1) = 2 n \, T(t)$ with
$1 < n$, $0 < f$, $0 < m < n$, $0 < t$, and $n f$ nonsquare, then
$\{0, m f - 1, (n - m) f, n f - 1\} \subseteq R_{n f}$. -/
theorem subset_triMultipleRemainders_of_triangular_quot_sub {n f m t : ℕ}
    (hn : 1 < n) (hf : 0 < f) (hm : 0 < m) (hmn : m < n) (ht : 0 < t)
    (hnsq : ¬IsSquare (n * f)) (hq : m * (m * f - 1) = 2 * n * triangular t) :
    {0, m * f - 1, (n - m) * f, n * f - 1} ⊆ triMultipleRemainders (n * f) := by
  have hk : 1 < n * f := by nlinarith
  have hmf : 1 ≤ m * f := Nat.mul_pos hm hf
  have hxi_pos : 0 < m * f - 1 := by
    by_contra! hle
    have hmf1 : m * f = 1 := by omega
    rw [hmf1, Nat.sub_self, mul_zero] at hq
    have hpos : 0 < 2 * n * triangular t := mul_pos (by omega) (triangular_pos_iff.mpr ht)
    omega
  have hsol : (n * f) * triangular t = triangular (m * f - 1) := by
    refine mul_triangular_eq_of_eq ?_
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hmf
    have hsub : m * f - 1 = u := by omega
    calc
      (n * f) * (t * (t + 1)) = (n * f) * (2 * triangular t) := by rw [two_mul_triangular]
      _ = f * (2 * n * triangular t) := by ring
      _ = f * (m * (m * f - 1)) := by rw [hq]
      _ = (m * f) * u := by rw [hsub]; ring
      _ = (m * f - 1) * (m * f - 1 + 1) := by rw [hsub, hu]; ring
  have hmod : (m * f - 1) % (n * f) = m * f - 1 := by
    have hlt : m * f < n * f := Nat.mul_lt_mul_of_pos_right hmn hf
    exact Nat.mod_eq_of_lt (by omega)
  have hxi_mem : m * f - 1 ∈ triMultipleRemainders (n * f) :=
    hmod ▸ mem_triMultipleRemainders_of_mul_triangular_eq (by omega) ht hxi_pos hsol
  intro μ hμ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl | rfl
  · exact zero_mem_triMultipleRemainders hk hnsq
  · exact hxi_mem
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
    have hcomp : n * f - 1 - (m * f - 1) = (n - m) * f := by
      rw [hd, Nat.add_sub_cancel_left, add_mul]; omega
    exact hcomp ▸ sub_one_sub_mem_triMultipleRemainders hk hnsq hxi_mem
  · exact sub_one_mem_triMultipleRemainders hk hnsq

/-- Cardinality bound $|R_{n f}| \ge 4$ in the sign-$-$ triangular-quotient case. -/
theorem four_le_card_triMultipleRemainders_of_triangular_quot_sub {n f m t : ℕ}
    (hn : 1 < n) (hf : 0 < f) (hm : 0 < m) (hmn : m < n) (ht : 0 < t)
    (hnsq : ¬IsSquare (n * f)) (hq : m * (m * f - 1) = 2 * n * triangular t) :
    4 ≤ (triMultipleRemainders (n * f)).card := by
  have hmf : 1 ≤ m * f := Nat.mul_pos hm hf
  have hxi_pos : 0 < m * f - 1 := by
    by_contra! hle
    have hmf1 : m * f = 1 := by omega
    rw [hmf1, Nat.sub_self, mul_zero] at hq
    have hpos : 0 < 2 * n * triangular t := mul_pos (by omega) (triangular_pos_iff.mpr ht)
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
  have hdf_pos : 0 < d * f := Nat.mul_pos (by omega) hf
  have hne : m * f - 1 ≠ d * f := by
    intro heq
    have hdm : d < m := Nat.lt_of_mul_lt_mul_right (by omega : d * f < m * f)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdm.le
    have hkf : k * f = 1 := by rw [hk, add_mul] at heq; omega
    have hf1 : f = 1 := Nat.eq_one_of_mul_eq_one_left hkf
    have hk1 : k = 1 := Nat.eq_one_of_mul_eq_one_right hkf
    subst hf1 hk1
    have hn_eq : n = 2 * m - 1 := by omega
    rw [hn_eq] at hq
    simp only [mul_one] at hq
    have hdvd1 : 2 * m - 1 ∣ m * (m - 1) := ⟨2 * triangular t, by rw [hq]; ring⟩
    have hgcd : 2 * m - 1 ∣ Nat.gcd (2 * m - 1) (m * (m - 1)) := Nat.dvd_gcd dvd_rfl hdvd1
    rw [(coprime_two_mul_sub_one_mul (by omega : 1 ≤ m)).gcd_eq_one] at hgcd
    have hle := Nat.le_of_dvd (by decide) hgcd
    omega
  have hmul : n * f = m * f + d * f := by rw [hd, add_mul]
  have hsub_eq : (n - m) * f = d * f := by rw [hd, Nat.add_sub_cancel_left]
  have hcard : ({0, m * f - 1, (n - m) * f, n * f - 1} : Finset ℕ).card = 4 := by
    rw [hsub_eq]
    exact card_four_eq_of_lt hxi_pos hdf_pos (by omega) (by omega) hne
  exact hcard ▸ Finset.card_le_card
    (subset_triMultipleRemainders_of_triangular_quot_sub hn hf hm hmn ht hnsq hq)

private lemma isSquare_right_of_mul_coprime {n b u : ℕ}
    (hb : 0 < b) (hcop : Nat.Coprime n b) (hsq : n * b = u * u) : IsSquare b := by
  set a := Nat.gcd b u
  set c := b / a
  set w := u / a
  have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left u hb
  have hbc : b = a * c := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b u)).symm
  have huw : u = a * w := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b u)).symm
  have hcop_cw : Nat.Coprime c w := by
    refine Nat.coprime_of_dvd' fun p _ hpc hpw ↦ ?_
    exact (mul_dvd_mul_iff_left ha_pos.ne').mp
      (by simpa using Nat.dvd_gcd (hbc ▸ mul_dvd_mul_left a hpc) (huw ▸ mul_dvd_mul_left a hpw))
  have hmul : n * c = a * (w * w) := by
    refine Nat.eq_of_mul_eq_mul_left ha_pos ?_
    calc
      a * (n * c) = n * (a * c) := by ring
      _ = n * b := by rw [← hbc]
      _ = u * u := hsq
      _ = a * (a * (w * w)) := by rw [huw]; ring
  have ha_dvd_c : a ∣ c :=
    (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_left b u)).dvd_of_dvd_mul_left ⟨w * w, hmul⟩
  have hc_dvd_a : c ∣ a :=
    (hcop_cw.mul_right hcop_cw).dvd_of_dvd_mul_right ⟨n, by rw [← hmul, mul_comm]⟩
  exact ⟨a, by rw [hbc, Nat.dvd_antisymm hc_dvd_a ha_dvd_c]⟩

/-- Existential realization for every $n > 1$: there exist $f, \nu, m$ with $0 < f$, $\nu < n$,
$\nu < n f$, $0 < m \le n / 2$, $n f$ nonsquare, $f \bmod n = \nu$, and
$\{0, m f, (n - m) f - 1, n f - 1\} \subseteq R_{n f}$. -/
theorem exists_factor_triMultipleRemainders {n : ℕ} (hn : 1 < n) :
    ∃ f ν m : ℕ, 0 < f ∧ ν < n ∧ ν < n * f ∧ 0 < m ∧ m ≤ n / 2 ∧
      ¬IsSquare (n * f) ∧ f % n = ν ∧
      {0, m * f, (n - m) * f - 1, n * f - 1} ⊆ triMultipleRemainders (n * f) := by
  by_cases hsq1 : IsSquare (n * (2 * n - 1))
  · have hnsq2 : ¬IsSquare (n * (6 * n - 1)) := by
      rintro ⟨v, hv⟩
      rcases hsq1 with ⟨u, hu⟩
      have hcop1 : Nat.Coprime n (2 * n - 1) := by
        refine Nat.coprime_of_dvd' fun p _ hpn hpb ↦ ?_
        have h1 : p ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpn 2) hpb
        have heq : 2 * n - (2 * n - 1) = 1 := by omega
        rwa [heq] at h1
      have hcop2 : Nat.Coprime n (6 * n - 1) := by
        refine Nat.coprime_of_dvd' fun p _ hpn hpb ↦ ?_
        have h1 : p ∣ 6 * n - (6 * n - 1) := Nat.dvd_sub (dvd_mul_of_dvd_right hpn 6) hpb
        have heq : 6 * n - (6 * n - 1) = 1 := by omega
        rwa [heq] at h1
      obtain ⟨a, ha⟩ := isSquare_right_of_mul_coprime (by omega) hcop1 hu
      obtain ⟨b, hb⟩ := isSquare_right_of_mul_coprime (by omega) hcop2 hv
      have hmod3 : (b * b) % 3 = 2 := by
        have heq : b * b = 3 * (a * a) + 2 := by
          zify [(by omega : 1 ≤ 2 * n), (by omega : 1 ≤ 6 * n)] at ha hb ⊢
          linear_combination -hb + 3 * ha
        rw [heq, Nat.mul_add_mod]
      have hsq3 : ((b % 3) * (b % 3)) % 3 = 2 := by
        have hcong : b * b ≡ (b % 3) * (b % 3) [MOD 3] :=
          (Nat.mod_modEq b 3).symm.mul (Nat.mod_modEq b 3).symm
        rwa [← hcong]
      have hcases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases hcases with h | h | h <;> simp [h] at hsq3
    refine ⟨6 * n - 1, n - 1, 1, by omega, by omega,
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right n (by omega)), by decide, by omega,
      hnsq2, ?_, subset_triMultipleRemainders_of_triangular_quot_add (t := 2)
        hn (by omega) (by decide) hn (by decide) hnsq2 (by rw [triangular_two]; omega)⟩
    have heq : 6 * n - 1 = n * 5 + (n - 1) := by omega
    rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨2 * n - 1, n - 1, 1, by omega, by omega,
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right n (by omega)), by decide, by omega,
      hsq1, ?_, subset_triMultipleRemainders_of_triangular_quot_add (t := 1)
        hn (by omega) (by decide) hn (by decide) hsq1 (by rw [triangular_one]; omega)⟩
    have heq : 2 * n - 1 = n * 1 + (n - 1) := by omega
    rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end FactorCongruences

end PaperLib.Nat
