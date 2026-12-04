module

public import PaperLib.NumberTheory.Analytic.ResonanceInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Bondarenko–Seip / Darbar–Maiti Long Resonators: Core Definitions and Euler Products

This module defines the iterated logarithms `log₂` and `log₃`, dyadic-exponential prime blocks
`resPrimeBlock`, resonator weights `resPrimeWeight` and `resPsi`, full and truncated squarefree
supports `resFullSupport` and `resTruncPrimes`, block-truncation slices `resRk` and `resRk'`, and
the resonator quotient `resQuotient`, together with their positivity, divisor-closure, and finite
Euler product factorization identities, under standard Lean axioms.

## Main declarations

- `AnalyticNumberTheory.log₂`, `AnalyticNumberTheory.log₂_def`, `AnalyticNumberTheory.log₃`,
  `AnalyticNumberTheory.log₃_def`, `AnalyticNumberTheory.log₃_eq_log_log₂`,
  `AnalyticNumberTheory.tendsto_log₂_atTop`, `AnalyticNumberTheory.tendsto_log₃_atTop`,
  `AnalyticNumberTheory.resPrimeBlock`, `AnalyticNumberTheory.resMaxBlock`,
  `AnalyticNumberTheory.resPrimes`, `AnalyticNumberTheory.resPrimeWeight`,
  `AnalyticNumberTheory.resPsi`, `AnalyticNumberTheory.resFullSupport`,
  `AnalyticNumberTheory.resTruncPrimes`, `AnalyticNumberTheory.resRk`,
  `AnalyticNumberTheory.resRk'`, `AnalyticNumberTheory.resQuotient`.
- `AnalyticNumberTheory.disjoint_resPrimeBlock`, `AnalyticNumberTheory.resPsi_nonneg`,
  `AnalyticNumberTheory.resPrimeWeight_pos_and_le_one`,
  `AnalyticNumberTheory.divisor_mem_resTruncPrimes`, `AnalyticNumberTheory.resPsi_mul_of_coprime`,
  `AnalyticNumberTheory.resPsi_le_of_dvd`,
  `AnalyticNumberTheory.sum_resTruncPrimes_psi_mul_sum_divisors_le`,
  `AnalyticNumberTheory.sum_resFullSupport_resPsi_sq_eq_prod`,
  `AnalyticNumberTheory.sum_resFullSupport_numerator_eq_prod`,
  `AnalyticNumberTheory.resQuotient_eq_prod`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace AnalyticNumberTheory

/-! ### Iterated Logarithms -/

section IteratedLogarithms

/-- Two-fold iterated natural logarithm $\log_2 x = \log(\log x)$. -/
noncomputable def log₂ (x : ℝ) : ℝ :=
  Real.log (Real.log x)

/-- Definitional equality for `AnalyticNumberTheory.log₂`. -/
theorem log₂_def (x : ℝ) : log₂ x = Real.log (Real.log x) := rfl

/-- Three-fold iterated natural logarithm $\log_3 x = \log(\log(\log x))$. -/
noncomputable def log₃ (x : ℝ) : ℝ :=
  Real.log (Real.log (Real.log x))

/-- Definitional equality for `AnalyticNumberTheory.log₃`. -/
theorem log₃_def (x : ℝ) : log₃ x = Real.log (Real.log (Real.log x)) := rfl

/-- Relating `log₃ x` to `Real.log (log₂ x)`. -/
theorem log₃_eq_log_log₂ (x : ℝ) : log₃ x = Real.log (log₂ x) := rfl

/-- `log₂ x → +∞` as `x → +∞`. -/
theorem tendsto_log₂_atTop : Tendsto log₂ atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- `log₃ x → +∞` as `x → +∞`. -/
theorem tendsto_log₃_atTop : Tendsto log₃ atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log₂_atTop

/-- If $e^e < N$, then $e < \log N$. -/
theorem log_gt_exp_one_of_lt {N : ℝ} (hN : Real.exp (Real.exp 1) < N) :
    Real.exp 1 < Real.log N := by
  rw [Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hN)]
  exact hN

/-- If $e^e < N$, then $1 < \log_2 N$. -/
theorem one_lt_log₂_of_lt {N : ℝ} (hN : Real.exp (Real.exp 1) < N) :
    1 < log₂ N := by
  rw [log₂_def, Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN))]
  exact log_gt_exp_one_of_lt hN

/-- If $e^e < N$, then $0 < \log_3 N$. -/
theorem log₃_pos_of_lt {N : ℝ} (hN : Real.exp (Real.exp 1) < N) :
    0 < log₃ N := by
  rw [log₃_eq_log_log₂]
  exact Real.log_pos (one_lt_log₂_of_lt hN)

/-- If $e^{e^e} \le N$, then $1 \le \log_3 N$. -/
theorem one_le_log₃_of_le {N : ℝ} (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) :
    1 ≤ log₃ N := by
  have hlog : Real.exp (Real.exp 1) ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hN)]
    exact hN
  have hlog2 : Real.exp 1 ≤ log₂ N := by
    rw [log₂_def, Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog)]
    exact hlog
  rw [log₃_eq_log_log₂, Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog2)]
  exact hlog2

end IteratedLogarithms

/-! ### Resonator Prime Blocks, Weights, and Truncated Supports -/

section ResonatorDefinitions

/-- The $k$-th dyadic-exponential prime block $\mathcal{P}_k$ of primes $p$ satisfying
$e^k \log N \log_2 N < p \le e^{k + 1} \log N \log_2 N$. -/
noncomputable def resPrimeBlock (N : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ Real.exp (k : ℝ) * Real.log N * log₂ N < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N)

/-- Definitional equality for `AnalyticNumberTheory.resPrimeBlock`. -/
theorem resPrimeBlock_def (N : ℝ) (k : ℕ) :
    resPrimeBlock N k =
      (Finset.Icc 2 ⌊Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ Real.exp (k : ℝ) * Real.log N * log₂ N < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N) :=
  rfl

/-- Membership characterization for `AnalyticNumberTheory.resPrimeBlock`. -/
@[simp, grind =]
theorem mem_resPrimeBlock {N : ℝ} {k p : ℕ} :
    p ∈ resPrimeBlock N k ↔
      p.Prime ∧ Real.exp (k : ℝ) * Real.log N * log₂ N < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp ((k : ℝ) + 1) * Real.log N * log₂ N := by
  rw [resPrimeBlock_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hp, hlo, hhi⟩ ↦ ⟨⟨hp.two_le, ?_⟩, hp, hlo, hhi⟩⟩
  exact Nat.le_floor hhi

/-- Every element of `AnalyticNumberTheory.resPrimeBlock N k` is prime. -/
theorem prime_of_mem_resPrimeBlock {N : ℝ} {k p : ℕ} (hp : p ∈ resPrimeBlock N k) :
    p.Prime :=
  (mem_resPrimeBlock.mp hp).1

/-- Distinct prime blocks `AnalyticNumberTheory.resPrimeBlock N k₁` and
`AnalyticNumberTheory.resPrimeBlock N k₂` are disjoint for all $N \in \mathbb{R}$. -/
theorem disjoint_resPrimeBlock (N : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (resPrimeBlock N k₁) (resPrimeBlock N k₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨hp_prime, hlo₁, hhi₁⟩ := mem_resPrimeBlock.mp hp₁
  obtain ⟨_, hlo₂, hhi₂⟩ := mem_resPrimeBlock.mp hp₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hy_pos : 0 < Real.log N * log₂ N := by
    have hprod : 0 < Real.exp ((k₁ : ℝ) + 1) * (Real.log N * log₂ N) := by
      linarith
    exact pos_of_mul_pos_right hprod (Real.exp_pos _).le
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hexp : Real.exp ((k₁ : ℝ) + 1) ≤ Real.exp (k₂ : ℝ) := Real.exp_le_exp.mpr hk_le
    have hcmp : Real.exp ((k₁ : ℝ) + 1) * (Real.log N * log₂ N) ≤
        Real.exp (k₂ : ℝ) * (Real.log N * log₂ N) :=
      mul_le_mul_of_nonneg_right hexp hy_pos.le
    linarith
  · have hk_le : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hexp : Real.exp ((k₂ : ℝ) + 1) ≤ Real.exp (k₁ : ℝ) := Real.exp_le_exp.mpr hk_le
    have hcmp : Real.exp ((k₂ : ℝ) + 1) * (Real.log N * log₂ N) ≤
        Real.exp (k₁ : ℝ) * (Real.log N * log₂ N) :=
      mul_le_mul_of_nonneg_right hexp hy_pos.le
    linarith

/-- Maximum block index $\lfloor (\log_2 N)^\delta \rfloor_+$. -/
noncomputable def resMaxBlock (δ N : ℝ) : ℕ :=
  Nat.floor ((log₂ N) ^ δ)

/-- Definitional equality for `AnalyticNumberTheory.resMaxBlock`. -/
theorem resMaxBlock_def (δ N : ℝ) :
    resMaxBlock δ N = Nat.floor ((log₂ N) ^ δ) := rfl

/-- The union $\mathcal{P} = \bigcup_{k = 1}^{\lfloor (\log_2 N)^\delta \rfloor_+} \mathcal{P}_k$
of resonator prime blocks. -/
noncomputable def resPrimes (δ N : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (resMaxBlock δ N)).biUnion (resPrimeBlock N)

/-- Definitional equality for `AnalyticNumberTheory.resPrimes`. -/
theorem resPrimes_def (δ N : ℝ) :
    resPrimes δ N = (Finset.Icc 1 (resMaxBlock δ N)).biUnion (resPrimeBlock N) := rfl

/-- Membership characterization for `AnalyticNumberTheory.resPrimes`. -/
@[simp, grind =]
theorem mem_resPrimes {δ N : ℝ} {p : ℕ} :
    p ∈ resPrimes δ N ↔ ∃ k ∈ Finset.Icc 1 (resMaxBlock δ N), p ∈ resPrimeBlock N k := by
  rw [resPrimes_def, Finset.mem_biUnion]

/-- Every element of `AnalyticNumberTheory.resPrimes δ N` is prime. -/
theorem prime_of_mem_resPrimes {δ N : ℝ} {p : ℕ} (hp : p ∈ resPrimes δ N) : p.Prime := by
  obtain ⟨_, _, hp_blk⟩ := mem_resPrimes.mp hp
  exact prime_of_mem_resPrimeBlock hp_blk

/-- The Bondarenko–Seip prime resonator weight
$\psi(p) = \sqrt{\frac{\log N \log_2 N}{\log_3 N}}\, p^{-1/2}
(\log p - \log(\log N \log_2 N))^{-1}$. -/
noncomputable def resPrimeWeight (N : ℝ) (p : ℕ) : ℝ :=
  Real.sqrt (Real.log N * log₂ N / log₃ N) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
    (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹

/-- Definitional equality for `AnalyticNumberTheory.resPrimeWeight`. -/
theorem resPrimeWeight_def (N : ℝ) (p : ℕ) :
    resPrimeWeight N p =
      Real.sqrt (Real.log N * log₂ N / log₃ N) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ := rfl

/-- The squarefree multiplicative resonator weight $\psi(n)$ supported on squarefree numbers
whose prime factors belong to `AnalyticNumberTheory.resPrimes δ N`. -/
noncomputable def resPsi (δ N : ℝ) : ℕ → ℝ :=
  sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p else 0)

/-- Definitional equality for `AnalyticNumberTheory.resPsi`. -/
theorem resPsi_def (δ N : ℝ) :
    resPsi δ N =
      sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p else 0) := rfl

@[simp, grind =]
theorem resPsi_zero (δ N : ℝ) : resPsi δ N 0 = 0 := by
  rw [resPsi_def, sqfreeMultR_zero]

@[simp, grind =]
theorem resPsi_one (δ N : ℝ) : resPsi δ N 1 = 1 := by
  rw [resPsi_def, sqfreeMultR_one]

@[simp, grind =]
theorem resPsi_prime (δ N : ℝ) {p : ℕ} (hp : p.Prime) :
    resPsi δ N p = if p ∈ resPrimes δ N then resPrimeWeight N p else 0 := by
  rw [resPsi_def, sqfreeMultR_prime _ hp]

/-- Evaluation of `AnalyticNumberTheory.resPsi` at a prime $p \in \mathcal{P}$. -/
theorem resPsi_prime_of_mem {δ N : ℝ} {p : ℕ} (hp : p ∈ resPrimes δ N) :
    resPsi δ N p = resPrimeWeight N p := by
  rw [resPsi_prime δ N (prime_of_mem_resPrimes hp), ite_eq_left hp]

/-- Vanishing of `AnalyticNumberTheory.resPsi` on non-squarefree arguments. -/
theorem resPsi_eq_zero_of_not_squarefree (δ N : ℝ) {n : ℕ} (hn : ¬ Squarefree n) :
    resPsi δ N n = 0 :=
  sqfreeMultR_eq_zero_of_not_squarefree _ hn

/-- Coprime multiplicativity of `AnalyticNumberTheory.resPsi`. -/
theorem resPsi_mul_of_coprime (δ N : ℝ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    resPsi δ N (m * n) = resPsi δ N m * resPsi δ N n :=
  sqfreeMultR_mul_of_coprime _ hcop

/-- The full squarefree support $\mathrm{sqfreeNumbersOfPrimes}(\mathcal{P})$ of the resonator
weights. -/
noncomputable def resFullSupport (δ N : ℝ) : Finset ℕ :=
  sqfreeNumbersOfPrimes (resPrimes δ N)

/-- Definitional equality for `AnalyticNumberTheory.resFullSupport`. -/
theorem resFullSupport_def (δ N : ℝ) :
    resFullSupport δ N = sqfreeNumbersOfPrimes (resPrimes δ N) := rfl

@[simp]
theorem one_mem_resFullSupport (δ N : ℝ) : 1 ∈ resFullSupport δ N :=
  one_mem_sqfreeNumbersOfPrimes (resPrimes δ N)

/-- Membership characterization for `AnalyticNumberTheory.resFullSupport`. -/
theorem mem_resFullSupport_iff {δ N : ℝ} {n : ℕ} :
    n ∈ resFullSupport δ N ↔ Squarefree n ∧ ∀ p ∈ n.primeFactors, p ∈ resPrimes δ N :=
  mem_sqfreeNumbersOfPrimes_iff (fun _ hp ↦ prime_of_mem_resPrimes hp)

/-- Every element of `AnalyticNumberTheory.resFullSupport δ N` is squarefree. -/
theorem squarefree_of_mem_resFullSupport {δ N : ℝ} {n : ℕ} (hn : n ∈ resFullSupport δ N) :
    Squarefree n :=
  (mem_resFullSupport_iff.mp hn).1

/-- Every element of `AnalyticNumberTheory.resFullSupport δ N` is strictly positive. -/
theorem pos_of_mem_resFullSupport {δ N : ℝ} {n : ℕ} (hn : n ∈ resFullSupport δ N) :
    0 < n :=
  Nat.pos_of_ne_zero (squarefree_of_mem_resFullSupport hn).ne_zero

/-- Divisor closure for `AnalyticNumberTheory.resFullSupport`. -/
theorem dvd_mem_resFullSupport {δ N : ℝ} {l n : ℕ} (hln : l ∣ n)
    (hn : n ∈ resFullSupport δ N) : l ∈ resFullSupport δ N := by
  obtain ⟨hn_sq, hn_supp⟩ := mem_resFullSupport_iff.mp hn
  refine mem_resFullSupport_iff.mpr ⟨hn_sq.squarefree_of_dvd hln, fun p hp ↦ ?_⟩
  exact hn_supp p (Nat.primeFactors_mono hln hn_sq.ne_zero hp)

/-- Vanishing of `AnalyticNumberTheory.resPsi` outside `AnalyticNumberTheory.resFullSupport`. -/
theorem resPsi_eq_zero_of_notMem_resFullSupport {δ N : ℝ} {n : ℕ}
    (hn : n ∉ resFullSupport δ N) : resPsi δ N n = 0 := by
  by_cases hn_sq : Squarefree n
  · have hnot : ¬ ∀ p ∈ n.primeFactors, p ∈ resPrimes δ N := fun h ↦
      hn (mem_resFullSupport_iff.mpr ⟨hn_sq, h⟩)
    push Not at hnot
    obtain ⟨p, hp, hp_not⟩ := hnot
    rw [resPsi_def, sqfreeMultR_def, ite_eq_left hn_sq]
    exact Finset.prod_eq_zero hp (ite_eq_right hp_not)
  · exact resPsi_eq_zero_of_not_squarefree δ N hn_sq

/-- The truncated resonator support $\mathcal{R}$ consisting of $n$ in
`resFullSupport δ N` having strictly fewer than $\frac{a \log N}{k^2 \log_3 N}$ prime divisors in
each block $\mathcal{P}_k$ ($1 \le k \le \lfloor (\log_2 N)^\delta \rfloor_+$). -/
noncomputable def resTruncPrimes (a δ N : ℝ) : Finset ℕ :=
  (resFullSupport δ N).filter fun n ↦
    ∀ k ∈ Finset.Icc 1 (resMaxBlock δ N),
      ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ) <
        a * Real.log N / ((k : ℝ) ^ 2 * log₃ N)

/-- Definitional equality for `AnalyticNumberTheory.resTruncPrimes`. -/
theorem resTruncPrimes_def (a δ N : ℝ) :
    resTruncPrimes a δ N =
      (resFullSupport δ N).filter fun n ↦
        ∀ k ∈ Finset.Icc 1 (resMaxBlock δ N),
          ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ) <
            a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) :=
  rfl

/-- Membership characterization for `AnalyticNumberTheory.resTruncPrimes`. -/
theorem mem_resTruncPrimes_iff {a δ N : ℝ} {n : ℕ} :
    n ∈ resTruncPrimes a δ N ↔
      n ∈ resFullSupport δ N ∧
        ∀ k ∈ Finset.Icc 1 (resMaxBlock δ N),
          ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ) <
            a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) := by
  rw [resTruncPrimes_def, Finset.mem_filter]

/-- Inclusion `AnalyticNumberTheory.resTruncPrimes a δ N ⊆ resFullSupport δ N`. -/
theorem resTruncPrimes_subset_resFullSupport (a δ N : ℝ) :
    resTruncPrimes a δ N ⊆ resFullSupport δ N :=
  Finset.filter_subset _ _

/-- Membership of `1` in `AnalyticNumberTheory.resTruncPrimes` whenever $a > 0$ and
$N > e^e$. -/
theorem one_mem_resTruncPrimes {a δ N : ℝ} (ha : 0 < a) (hN : Real.exp (Real.exp 1) < N) :
    1 ∈ resTruncPrimes a δ N := by
  refine mem_resTruncPrimes_iff.mpr ⟨one_mem_resFullSupport δ N, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hlogN : 0 < Real.log N := lt_trans (Real.exp_pos 1) (log_gt_exp_one_of_lt hN)
  have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  simp only [Nat.primeFactors_one, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
  positivity

/-- Divisor closure for `AnalyticNumberTheory.resTruncPrimes`: every divisor of an element of
$\mathcal{R}$ lies in $\mathcal{R}$. -/
theorem divisor_mem_resTruncPrimes {a δ N : ℝ} {l n : ℕ} (hln : l ∣ n)
    (hn : n ∈ resTruncPrimes a δ N) : l ∈ resTruncPrimes a δ N := by
  obtain ⟨hn_full, hn_blk⟩ := mem_resTruncPrimes_iff.mp hn
  have hn_ne : n ≠ 0 := (pos_of_mem_resFullSupport hn_full).ne'
  refine mem_resTruncPrimes_iff.mpr ⟨dvd_mem_resFullSupport hln hn_full, fun k hk ↦ ?_⟩
  have hsub : l.primeFactors ∩ resPrimeBlock N k ⊆ n.primeFactors ∩ resPrimeBlock N k :=
    Finset.inter_subset_inter_right (Nat.primeFactors_mono hln hn_ne)
  exact lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hn_blk k hk)

/-- The exceptional set $\mathcal{R}_k \cap \mathrm{supp}(\psi)$ of elements in
`resFullSupport δ N` having at least $\frac{a \log N}{k^2 \log_3 N}$ prime factors in
$\mathcal{P}_k$. -/
noncomputable def resRk (a δ N : ℝ) (k : ℕ) : Finset ℕ :=
  (resFullSupport δ N).filter fun n ↦
    a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
      ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ)

/-- Definitional equality for `AnalyticNumberTheory.resRk`. -/
theorem resRk_def (a δ N : ℝ) (k : ℕ) :
    resRk a δ N k =
      (resFullSupport δ N).filter fun n ↦
        a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
          ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ) :=
  rfl

/-- Membership characterization for `AnalyticNumberTheory.resRk`. -/
theorem mem_resRk_iff {a δ N : ℝ} {k n : ℕ} :
    n ∈ resRk a δ N k ↔
      n ∈ resFullSupport δ N ∧
        a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤
          ((n.primeFactors ∩ resPrimeBlock N k).card : ℝ) := by
  rw [resRk_def, Finset.mem_filter]

/-- The block-restricted exceptional set $\mathcal{R}'_k \cap \mathrm{supp}(\psi)$ of squarefree
integers supported entirely on $\mathcal{P}_k$ with at least $\frac{a \log N}{k^2 \log_3 N}$ prime
factors. -/
noncomputable def resRk' (a _δ N : ℝ) (k : ℕ) : Finset ℕ :=
  (sqfreeNumbersOfPrimes (resPrimeBlock N k)).filter fun n ↦
    a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤ (n.primeFactors.card : ℝ)

/-- Definitional equality for `AnalyticNumberTheory.resRk'`. -/
theorem resRk'_def (a δ N : ℝ) (k : ℕ) :
    resRk' a δ N k =
      (sqfreeNumbersOfPrimes (resPrimeBlock N k)).filter fun n ↦
        a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤ (n.primeFactors.card : ℝ) :=
  rfl

/-- Membership characterization for `AnalyticNumberTheory.resRk'`. -/
theorem mem_resRk'_iff {a δ N : ℝ} {k n : ℕ} :
    n ∈ resRk' a δ N k ↔
      n ∈ sqfreeNumbersOfPrimes (resPrimeBlock N k) ∧
        a * Real.log N / ((k : ℝ) ^ 2 * log₃ N) ≤ (n.primeFactors.card : ℝ) := by
  rw [resRk'_def, Finset.mem_filter]

/-- Decomposition $\mathcal{R} = \mathrm{resFullSupport}(\delta, N) \setminus
\bigcup_{k = 1}^{\lfloor (\log_2 N)^\delta \rfloor_+} \mathcal{R}_k$. -/
theorem resTruncPrimes_eq_sdiff_biUnion_resRk (a δ N : ℝ) :
    resTruncPrimes a δ N =
      resFullSupport δ N \ (Finset.Icc 1 (resMaxBlock δ N)).biUnion (resRk a δ N) := by
  ext n
  simp only [mem_resTruncPrimes_iff, Finset.mem_sdiff, Finset.mem_biUnion, mem_resRk_iff,
    not_exists, not_and, not_le]
  exact ⟨fun ⟨hn, h⟩ ↦ ⟨hn, fun k hk _ ↦ h k hk⟩, fun ⟨hn, h⟩ ↦ ⟨hn, fun k hk ↦ h k hk hn⟩⟩

/-- The resonator divisor-ratio quotient
$\mathcal{A}_N = \frac{1}{\sum_{m} \psi(m)^2} \sum_{n} \frac{\psi(n)}{\sqrt{n}}
\sum_{l \mid n} \psi(l) \sqrt{l}$. -/
noncomputable def resQuotient (_a δ N : ℝ) : ℝ :=
  (∑ n ∈ resFullSupport δ N,
    (resPsi δ N n / Real.sqrt (n : ℝ)) *
      ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ)) /
    (∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2)

/-- Definitional equality for `AnalyticNumberTheory.resQuotient`. -/
theorem resQuotient_def (a δ N : ℝ) :
    resQuotient a δ N =
      (∑ n ∈ resFullSupport δ N,
        (resPsi δ N n / Real.sqrt (n : ℝ)) *
          ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ)) /
        (∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2) :=
  rfl

end ResonatorDefinitions

/-! ### Positivity, Weight Bounds, Infinite-Sum Agreement, and Euler Products -/

section PositivityAndEulerProducts

/-- Logarithmic spacing bounds on `resPrimeBlock N k`. -/
theorem log_sub_log_of_mem_resPrimeBlock {N : ℝ} (hN : Real.exp (Real.exp 1) < N)
    {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ resPrimeBlock N k) :
    (k : ℝ) < Real.log (p : ℝ) - Real.log (Real.log N * log₂ N) ∧
      Real.log (p : ℝ) - Real.log (Real.log N * log₂ N) ≤ (k : ℝ) + 1 := by
  obtain ⟨hp_prime, hlo, hhi⟩ := mem_resPrimeBlock.mp hp
  have hlogN : Real.exp 1 < Real.log N := log_gt_exp_one_of_lt hN
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) hlogN
  have hlog2 : 1 < log₂ N := one_lt_log₂_of_lt hN
  have hy_pos : 0 < Real.log N * log₂ N := mul_pos hlogN_pos (zero_lt_one.trans hlog2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hexp_pos : 0 < Real.exp (k : ℝ) * (Real.log N * log₂ N) := by positivity
  have hlog_lo : Real.log (Real.exp (k : ℝ) * (Real.log N * log₂ N)) < Real.log (p : ℝ) :=
    Real.log_lt_log hexp_pos (by simpa [mul_assoc] using hlo)
  have hlog_hi : Real.log (p : ℝ) ≤ Real.log (Real.exp ((k : ℝ) + 1) * (Real.log N * log₂ N)) :=
    Real.log_le_log hp_pos (by simpa [mul_assoc] using hhi)
  rw [Real.log_mul (Real.exp_pos _).ne' hy_pos.ne', Real.log_exp] at hlog_lo hlog_hi
  have _ := hk
  constructor <;> linarith

/-- Strict positivity of `AnalyticNumberTheory.resPrimeWeight` on `resPrimes δ N` when
$N > e^e$. -/
theorem resPrimeWeight_pos_of_mem {δ N : ℝ} (hN : Real.exp (Real.exp 1) < N)
    {p : ℕ} (hp : p ∈ resPrimes δ N) : 0 < resPrimeWeight N p := by
  obtain ⟨k, hk, hp_blk⟩ := mem_resPrimes.mp hp
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hlog_sub := (log_sub_log_of_mem_resPrimeBlock hN hk1 hp_blk).1
  have hlog_pos : 0 < Real.log (p : ℝ) - Real.log (Real.log N * log₂ N) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    linarith
  have hlogN : Real.exp 1 < Real.log N := log_gt_exp_one_of_lt hN
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) hlogN
  have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
  have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
  rw [resPrimeWeight_def]
  positivity

/-- Explicit blockwise upper bound for `AnalyticNumberTheory.resPrimeWeight N p` on
$\mathcal{P}_k$. -/
theorem resPrimeWeight_le_of_mem_resPrimeBlock {N : ℝ} (hN : Real.exp (Real.exp 1) < N)
    {k p : ℕ} (hk : 1 ≤ k) (hp : p ∈ resPrimeBlock N k) :
    resPrimeWeight N p ≤ ((k : ℝ) * Real.exp ((k : ℝ) / 2) * Real.sqrt (log₃ N))⁻¹ := by
  obtain ⟨hp_prime, hlo, _⟩ := mem_resPrimeBlock.mp hp
  have hlogN : Real.exp 1 < Real.log N := log_gt_exp_one_of_lt hN
  have hlogN_pos : 0 < Real.log N := lt_trans (Real.exp_pos 1) hlogN
  have hlog2 : 0 < log₂ N := zero_lt_one.trans (one_lt_log₂_of_lt hN)
  have hlog3 : 0 < log₃ N := log₃_pos_of_lt hN
  have hy_pos : 0 < Real.log N * log₂ N := mul_pos hlogN_pos hlog2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hinv_log : (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹ ≤ (k : ℝ)⁻¹ :=
    inv_anti₀ hk_pos (log_sub_log_of_mem_resPrimeBlock hN hk hp).1.le
  have hsqrt_le : Real.exp ((k : ℝ) / 2) * Real.sqrt (Real.log N * log₂ N) ≤ Real.sqrt (p : ℝ) := by
    have heq : Real.exp ((k : ℝ) / 2) = Real.sqrt (Real.exp (k : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [heq, ← Real.sqrt_mul (Real.exp_pos _).le]
    exact Real.sqrt_le_sqrt (by simpa [mul_assoc] using hlo.le)
  have hrpow_le : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (Real.exp ((k : ℝ) / 2) * Real.sqrt (Real.log N * log₂ N))⁻¹ := by
    rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (by positivity) hsqrt_le
  rw [resPrimeWeight_def, Real.sqrt_div hy_pos.le (log₃ N)]
  have hsq_ne : Real.sqrt (Real.log N * log₂ N) ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  calc Real.sqrt (Real.log N * log₂ N) / Real.sqrt (log₃ N) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (p : ℝ) - Real.log (Real.log N * log₂ N))⁻¹
      ≤ Real.sqrt (Real.log N * log₂ N) / Real.sqrt (log₃ N) *
          (Real.exp ((k : ℝ) / 2) * Real.sqrt (Real.log N * log₂ N))⁻¹ * (k : ℝ)⁻¹ := by
        gcongr
        · exact inv_nonneg.mpr (by linarith [(log_sub_log_of_mem_resPrimeBlock hN hk hp).1])
    _ = ((k : ℝ) * Real.exp ((k : ℝ) / 2) * Real.sqrt (log₃ N))⁻¹ := by field_simp

/-- Strict bound $e^e < N$ from $e^{e^e} \le N$. -/
theorem exp_exp_one_lt_of_le {N : ℝ}
    (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) : Real.exp (Real.exp 1) < N := by
  have h1 : Real.exp 1 < Real.exp (Real.exp 1) := by simp
  exact lt_of_lt_of_le (Real.exp_lt_exp.mpr h1) hN

/-- Uniform positivity and unit upper bound $0 < \psi(p) \le 1$ for $p \in \mathcal{P}$ and
$N \ge e^{e^e}$. -/
theorem resPrimeWeight_pos_and_le_one {δ N : ℝ}
    (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) {p : ℕ} (hp : p ∈ resPrimes δ N) :
    0 < resPsi δ N p ∧ resPsi δ N p ≤ 1 := by
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN
  rw [resPsi_prime_of_mem hp]
  refine ⟨resPrimeWeight_pos_of_mem hN' hp, ?_⟩
  obtain ⟨k, hk, hp_blk⟩ := mem_resPrimes.mp hp
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have h2 : (1 : ℝ) ≤ Real.exp ((k : ℝ) / 2) := Real.one_le_exp (by positivity)
  have h3 : (1 : ℝ) ≤ Real.sqrt (log₃ N) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_log₃_of_le hN)
  have h12 : (1 : ℝ) ≤ (k : ℝ) * Real.exp ((k : ℝ) / 2) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  have hden : (1 : ℝ) ≤ (k : ℝ) * Real.exp ((k : ℝ) / 2) * Real.sqrt (log₃ N) :=
    one_le_mul_of_one_le_of_one_le h12 h3
  exact (resPrimeWeight_le_of_mem_resPrimeBlock hN' hk1 hp_blk).trans (inv_le_one_of_one_le₀ hden)

/-- Nonnegativity of `AnalyticNumberTheory.resPsi` for $N > e^e$. -/
theorem resPsi_nonneg {δ N : ℝ} (hN : Real.exp (Real.exp 1) < N) (n : ℕ) :
    0 ≤ resPsi δ N n := by
  refine sqfreeMultR_nonneg (fun p _ ↦ ?_) n
  split_ifs with hmem
  · exact (resPrimeWeight_pos_of_mem hN hmem).le
  · exact le_rfl

/-- Strict positivity of `AnalyticNumberTheory.resPsi` on `resFullSupport δ N` for $N > e^e$. -/
theorem resPsi_pos_of_mem_resFullSupport {δ N : ℝ} (hN : Real.exp (Real.exp 1) < N)
    {n : ℕ} (hn : n ∈ resFullSupport δ N) : 0 < resPsi δ N n := by
  obtain ⟨hn_sq, hn_supp⟩ := mem_resFullSupport_iff.mp hn
  rw [resPsi_def, sqfreeMultR_def, ite_eq_left hn_sq]
  refine Finset.prod_pos fun p hp ↦ ?_
  rw [ite_eq_left (hn_supp p hp)]
  exact resPrimeWeight_pos_of_mem hN (hn_supp p hp)

/-- Unit upper bound `resPsi δ N n ≤ 1` for all $n \in \mathbb{N}$ when $N \ge e^{e^e}$. -/
theorem resPsi_le_one {δ N : ℝ} (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) (n : ℕ) :
    resPsi δ N n ≤ 1 := by
  by_cases hn : n ∈ resFullSupport δ N
  · obtain ⟨hn_sq, hn_supp⟩ := mem_resFullSupport_iff.mp hn
    rw [resPsi_def, sqfreeMultR_def, ite_eq_left hn_sq]
    calc ∏ p ∈ n.primeFactors, (if p ∈ resPrimes δ N then resPrimeWeight N p else 0)
        ≤ ∏ _p ∈ n.primeFactors, (1 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
          · rw [ite_eq_left (hn_supp p hp)]
            have hw := resPrimeWeight_pos_and_le_one hN (hn_supp p hp)
            rw [resPsi_prime_of_mem (hn_supp p hp)] at hw
            exact hw.1.le
          · rw [ite_eq_left (hn_supp p hp)]
            have hw := resPrimeWeight_pos_and_le_one hN (hn_supp p hp)
            rw [resPsi_prime_of_mem (hn_supp p hp)] at hw
            exact hw.2
      _ = 1 := Finset.prod_const_one
  · rw [resPsi_eq_zero_of_notMem_resFullSupport hn]
    exact zero_le_one

/-- Divisor monotonicity `resPsi δ N n ≤ resPsi δ N m` whenever $m \mid n$,
$n \in \mathrm{resFullSupport}(\delta, N)$, and $N \ge e^{e^e}$. -/
theorem resPsi_le_of_dvd {δ N : ℝ} (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N)
    {m n : ℕ} (hmn : m ∣ n) (hn : n ∈ resFullSupport δ N) :
    resPsi δ N n ≤ resPsi δ N m := by
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN
  have hn_sq : Squarefree n := squarefree_of_mem_resFullSupport hn
  obtain ⟨k, rfl⟩ := hmn
  have hcop : Nat.Coprime m k := Nat.coprime_of_squarefree_mul hn_sq
  rw [resPsi_mul_of_coprime δ N hcop]
  exact mul_le_of_le_one_right (resPsi_nonneg hN' m) (resPsi_le_one hN k)

/-- Multiplicative monotonicity `resPsi δ N (m * l) ≤ resPsi δ N m` for $N \ge e^{e^e}$. -/
theorem resPsi_mul_le_left {δ N : ℝ} (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) (m l : ℕ) :
    resPsi δ N (m * l) ≤ resPsi δ N m := by
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN
  by_cases hml : m * l ∈ resFullSupport δ N
  · exact resPsi_le_of_dvd hN (dvd_mul_right m l) hml
  · rw [resPsi_eq_zero_of_notMem_resFullSupport hml]
    exact resPsi_nonneg hN' m

/-- Strict positivity of the denominator $\sum_{m \in \mathrm{resFullSupport}} \psi(m)^2$ for all
$\delta, N \in \mathbb{R}$. -/
theorem sum_resFullSupport_resPsi_sq_pos (δ N : ℝ) :
    0 < ∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2 := by
  refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, one_mem_resFullSupport δ N, ?_⟩
  rw [resPsi_one]
  norm_num

/-- Agreement of the finite denominator sum with the infinite `tsum` over $\mathbb{N}$. -/
theorem tsum_resPsi_sq_eq_sum_resFullSupport (δ N : ℝ) :
    (∑' m : ℕ, (resPsi δ N m) ^ 2) = ∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2 := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [resPsi_eq_zero_of_notMem_resFullSupport hm, zero_pow two_ne_zero]

/-- Agreement of the finite numerator sum with the infinite `tsum` over $\mathbb{N}$. -/
theorem tsum_resPsi_numerator_eq_sum_resFullSupport (δ N : ℝ) :
    (∑' n : ℕ, (resPsi δ N n / Real.sqrt (n : ℝ)) *
        ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ)) =
      ∑ n ∈ resFullSupport δ N, (resPsi δ N n / Real.sqrt (n : ℝ)) *
        ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ) := by
  refine tsum_eq_sum fun n hn ↦ ?_
  rw [resPsi_eq_zero_of_notMem_resFullSupport hn, zero_div, zero_mul]

/-- Infinite-series representation of `AnalyticNumberTheory.resQuotient`. -/
theorem resQuotient_eq_tsum (a δ N : ℝ) :
    resQuotient a δ N =
      (∑' n : ℕ, (resPsi δ N n / Real.sqrt (n : ℝ)) *
          ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ)) /
        (∑' m : ℕ, (resPsi δ N m) ^ 2) := by
  rw [resQuotient_def, tsum_resPsi_numerator_eq_sum_resFullSupport,
    tsum_resPsi_sq_eq_sum_resFullSupport]

/-- Divisor-sum $L^2$ upper bound on $\mathcal{R}$:
$\sum_{n \in \mathcal{R}} \psi(n) \sum_{l \mid n} \psi(l) \le
|\mathcal{R}| \sum_{m \in \mathcal{R}} \psi(m)^2$. -/
theorem sum_resTruncPrimes_psi_mul_sum_divisors_le {a δ N : ℝ}
    (hN : Real.exp (Real.exp (Real.exp 1)) ≤ N) :
    ∑ n ∈ resTruncPrimes a δ N, resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l ≤
      ((resTruncPrimes a δ N).card : ℝ) * ∑ m ∈ resTruncPrimes a δ N, (resPsi δ N m) ^ 2 := by
  have hN' : Real.exp (Real.exp 1) < N := exp_exp_one_lt_of_le hN
  have hswap :
      ∑ n ∈ resTruncPrimes a δ N, ∑ l ∈ n.divisors, resPsi δ N n * resPsi δ N l =
        ∑ l ∈ resTruncPrimes a δ N,
          ∑ n ∈ (resTruncPrimes a δ N).filter (fun n ↦ l ∣ n),
            resPsi δ N n * resPsi δ N l := by
    calc ∑ n ∈ resTruncPrimes a δ N, ∑ l ∈ n.divisors, resPsi δ N n * resPsi δ N l
        = ∑ n ∈ resTruncPrimes a δ N, ∑ l ∈ resTruncPrimes a δ N,
            if l ∣ n then resPsi δ N n * resPsi δ N l else 0 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext l
          simp only [Nat.mem_divisors, Finset.mem_filter, ne_eq]
          have hn_ne : n ≠ 0 :=
            (pos_of_mem_resFullSupport (resTruncPrimes_subset_resFullSupport _ _ _ hn)).ne'
          exact ⟨fun ⟨hln, _⟩ ↦ ⟨divisor_mem_resTruncPrimes hln hn, hln⟩,
            fun ⟨_, hln⟩ ↦ ⟨hln, hn_ne⟩⟩
      _ = ∑ l ∈ resTruncPrimes a δ N, ∑ n ∈ resTruncPrimes a δ N,
            if l ∣ n then resPsi δ N n * resPsi δ N l else 0 := Finset.sum_comm
      _ = ∑ l ∈ resTruncPrimes a δ N,
            ∑ n ∈ (resTruncPrimes a δ N).filter (fun n ↦ l ∣ n),
              resPsi δ N n * resPsi δ N l := by
          refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_filter _ _).symm
  calc ∑ n ∈ resTruncPrimes a δ N, resPsi δ N n * ∑ l ∈ n.divisors, resPsi δ N l
      = ∑ n ∈ resTruncPrimes a δ N, ∑ l ∈ n.divisors, resPsi δ N n * resPsi δ N l := by
        refine Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
    _ = ∑ l ∈ resTruncPrimes a δ N,
          ∑ n ∈ (resTruncPrimes a δ N).filter (fun n ↦ l ∣ n),
            resPsi δ N n * resPsi δ N l := hswap
    _ ≤ ∑ l ∈ resTruncPrimes a δ N,
          ∑ _n ∈ (resTruncPrimes a δ N).filter (fun n ↦ l ∣ n), (resPsi δ N l) ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨hn_R, hln⟩ := Finset.mem_filter.mp hn
        have hn_full : n ∈ resFullSupport δ N := resTruncPrimes_subset_resFullSupport _ _ _ hn_R
        have hle := resPsi_le_of_dvd hN hln hn_full
        calc resPsi δ N n * resPsi δ N l
            ≤ resPsi δ N l * resPsi δ N l :=
              mul_le_mul_of_nonneg_right hle (resPsi_nonneg hN' l)
          _ = (resPsi δ N l) ^ 2 := (sq _).symm
    _ = ∑ l ∈ resTruncPrimes a δ N,
          (((resTruncPrimes a δ N).filter (fun n ↦ l ∣ n)).card : ℝ) * (resPsi δ N l) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ resTruncPrimes a δ N,
          ((resTruncPrimes a δ N).card : ℝ) * (resPsi δ N l) ^ 2 := by
        refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    _ = ((resTruncPrimes a δ N).card : ℝ) * ∑ m ∈ resTruncPrimes a δ N, (resPsi δ N m) ^ 2 :=
        (Finset.mul_sum _ _ _).symm

private lemma prod_sqrt_natCast (S : Finset ℕ) :
    Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p), ih]

/-- Distributivity of `Real.rpow` over finite products of natural numbers. -/
theorem prod_natCast_rpow' (S : Finset ℕ) (α : ℝ) :
    ((∏ p ∈ S, p : ℕ) : ℝ) ^ α = ∏ p ∈ S, (p : ℝ) ^ α := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

/-- Pointwise multiplicativity of `sqfreeMultR` on `sqfreeNumbersOfPrimes Q`. -/
theorem sqfreeMultR_mul_func {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime)
    (u v : ℕ → ℝ) {l : ℕ} (hl : l ∈ sqfreeNumbersOfPrimes Q) :
    sqfreeMultR (fun p ↦ u p * v p) l = sqfreeMultR u l * sqfreeMultR v l := by
  have hl_sq : Squarefree l := ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hl).1
  rw [sqfreeMultR_def, ite_eq_left hl_sq, sqfreeMultR_def, ite_eq_left hl_sq,
    sqfreeMultR_def, ite_eq_left hl_sq, Finset.prod_mul_distrib]

/-- Euler product identity for divisor sums of multiplicative weights on
`sqfreeNumbersOfPrimes`. -/
theorem sum_sqfreeNumbersOfPrimes_mul_sum_divisors {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime) (u v : ℕ → ℝ) :
    ∑ n ∈ sqfreeNumbersOfPrimes Q,
      sqfreeMultR u n * ∑ l ∈ n.divisors, sqfreeMultR v l =
        ∏ p ∈ Q, (1 + u p * v p + u p) := by
  classical
  have htriple := sum_coprime_pairs_sqfreeMultR hQ (fun p ↦ u p * v p) u (fun _ ↦ 0)
  have h0_eq : ∀ k ∈ sqfreeNumbersOfPrimes Q,
      sqfreeMultR (fun _ ↦ (0 : ℝ)) k = if k = 1 then 1 else 0 := fun k hk ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · rw [ite_eq_right hk1]
      have hk_pos : 0 < k := pos_of_mem_sqfreeNumbersOfPrimes hQ hk
      have hk_gt1 : 1 < k := by omega
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
      have hp_mem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hk_pos.ne'⟩
      have hk_sq : Squarefree k := ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hk).1
      rw [sqfreeMultR_def, ite_eq_left hk_sq]
      exact Finset.prod_eq_zero hp_mem rfl
  have hcoll :
      ∑ l ∈ sqfreeNumbersOfPrimes Q, sqfreeMultR (fun p ↦ u p * v p) l *
        ∑ d ∈ (sqfreeNumbersOfPrimes Q).filter (Nat.Coprime · l),
          ∑ k ∈ (sqfreeNumbersOfPrimes Q).filter (fun k ↦ Nat.Coprime k l ∧ Nat.Coprime k d),
            sqfreeMultR u d * sqfreeMultR (fun _ ↦ (0 : ℝ)) k =
        ∑ l ∈ sqfreeNumbersOfPrimes Q,
          ∑ d ∈ (sqfreeNumbersOfPrimes Q).filter (Nat.Coprime · l),
            sqfreeMultR u (l * d) * sqfreeMultR v l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hcop : Nat.Coprime l d := (Finset.mem_filter.mp hd).2.symm
    have hk_sum :
        (∑ k ∈ (sqfreeNumbersOfPrimes Q).filter (fun k ↦ Nat.Coprime k l ∧ Nat.Coprime k d),
          sqfreeMultR u d * sqfreeMultR (fun _ ↦ (0 : ℝ)) k) = sqfreeMultR u d := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hk_full : k ∈ sqfreeNumbersOfPrimes Q := (Finset.mem_filter.mp hk).1
        rw [h0_eq k hk_full, ite_eq_right hk1, mul_zero]
      · intro h1
        exfalso
        apply h1
        exact Finset.mem_filter.mpr ⟨one_mem_sqfreeNumbersOfPrimes Q,
          ⟨Nat.coprime_one_left l, Nat.coprime_one_left d⟩⟩
    rw [hk_sum, sqfreeMultR_mul_func hQ u v hl, mul_right_comm, sqfreeMultR_mul_of_coprime u hcop]
  rw [hcoll] at htriple
  have hbij :
      ∑ n ∈ sqfreeNumbersOfPrimes Q, sqfreeMultR u n * ∑ l ∈ n.divisors, sqfreeMultR v l =
        ∑ l ∈ sqfreeNumbersOfPrimes Q,
          ∑ d ∈ (sqfreeNumbersOfPrimes Q).filter (Nat.Coprime · l),
            sqfreeMultR u (l * d) * sqfreeMultR v l := by
    simp_rw [Finset.mul_sum]
    have hlhs :
        ∑ n ∈ sqfreeNumbersOfPrimes Q, ∑ l ∈ n.divisors, sqfreeMultR u n * sqfreeMultR v l =
          ∑ x ∈ (sqfreeNumbersOfPrimes Q).sigma Nat.divisors,
            sqfreeMultR u x.1 * sqfreeMultR v x.2 := by
      rw [Finset.sum_sigma']
    have hrhs :
        ∑ l ∈ sqfreeNumbersOfPrimes Q,
            ∑ d ∈ (sqfreeNumbersOfPrimes Q).filter (Nat.Coprime · l),
              sqfreeMultR u (l * d) * sqfreeMultR v l =
          ∑ y ∈ (sqfreeNumbersOfPrimes Q).sigma
              (fun l ↦ (sqfreeNumbersOfPrimes Q).filter (Nat.Coprime · l)),
            sqfreeMultR u (y.1 * y.2) * sqfreeMultR v y.1 := by
      rw [Finset.sum_sigma']
    rw [hlhs, hrhs]
    refine Finset.sum_bij'
      (fun x _ ↦ ⟨x.2, x.1 / x.2⟩)
      (fun y _ ↦ ⟨y.1 * y.2, y.1⟩)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨hn, hln⟩ := Finset.mem_sigma.mp hx
      obtain ⟨hdiv, hn0⟩ := Nat.mem_divisors.mp hln
      have hn_sq : Squarefree x.1 := ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hn).1
      have hn_supp : ∀ p ∈ x.1.primeFactors, p ∈ Q :=
        ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hn).2
      have hl_mem : x.2 ∈ sqfreeNumbersOfPrimes Q := by
        refine (mem_sqfreeNumbersOfPrimes_iff hQ).mpr ⟨hn_sq.squarefree_of_dvd hdiv, fun p hp ↦ ?_⟩
        exact hn_supp p (Nat.primeFactors_mono hdiv hn0 hp)
      have hd_dvd : x.1 / x.2 ∣ x.1 := Nat.div_dvd_of_dvd hdiv
      have hd_mem : x.1 / x.2 ∈ sqfreeNumbersOfPrimes Q := by
        refine (mem_sqfreeNumbersOfPrimes_iff hQ).mpr
          ⟨hn_sq.squarefree_of_dvd hd_dvd, fun p hp ↦ ?_⟩
        exact hn_supp p (Nat.primeFactors_mono hd_dvd hn0 hp)
      have hmul : x.1 / x.2 * x.2 = x.1 := Nat.div_mul_cancel hdiv
      have hsq_mul : Squarefree (x.1 / x.2 * x.2) := by rwa [hmul]
      have hcop : Nat.Coprime (x.1 / x.2) x.2 := Nat.coprime_of_squarefree_mul hsq_mul
      exact Finset.mem_sigma.mpr ⟨hl_mem, Finset.mem_filter.mpr ⟨hd_mem, hcop⟩⟩
    · obtain ⟨hl, hd_fil⟩ := Finset.mem_sigma.mp hy
      obtain ⟨hd, hcop⟩ := Finset.mem_filter.mp hd_fil
      have hl_sq : Squarefree y.1 := ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hl).1
      have hd_sq : Squarefree y.2 := ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hd).1
      have hmul_sq : Squarefree (y.1 * y.2) := (Nat.squarefree_mul hcop.symm).mpr ⟨hl_sq, hd_sq⟩
      have hmul_mem : y.1 * y.2 ∈ sqfreeNumbersOfPrimes Q := by
        refine (mem_sqfreeNumbersOfPrimes_iff hQ).mpr ⟨hmul_sq, fun p hp ↦ ?_⟩
        rw [Nat.primeFactors_mul hl_sq.ne_zero hd_sq.ne_zero, Finset.mem_union] at hp
        rcases hp with hp | hp
        · exact ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hl).2 p hp
        · exact ((mem_sqfreeNumbersOfPrimes_iff hQ).mp hd).2 p hp
      exact Finset.mem_sigma.mpr
        ⟨hmul_mem, Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hmul_sq.ne_zero⟩⟩
    · obtain ⟨_, hln⟩ := Finset.mem_sigma.mp hx
      have hdiv : x.2 ∣ x.1 := (Nat.mem_divisors.mp hln).1
      exact Sigma.ext (Nat.mul_div_cancel' hdiv) (heq_of_eq rfl)
    · obtain ⟨hl, _⟩ := Finset.mem_sigma.mp hy
      have hl_pos : 0 < y.1 := pos_of_mem_sqfreeNumbersOfPrimes hQ hl
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 hl_pos))
    · obtain ⟨_, hln⟩ := Finset.mem_sigma.mp hx
      have hdiv : x.2 ∣ x.1 := (Nat.mem_divisors.mp hln).1
      dsimp only
      rw [Nat.mul_div_cancel' hdiv]
  rw [hbij, htriple]
  refine Finset.prod_congr rfl fun p _ ↦ by ring

/-- Multiplicative representation of $\psi(n)/\sqrt{n}$ on `resFullSupport`. -/
theorem resPsi_div_sqrt_eq_sqfreeMultR (δ N : ℝ) {n : ℕ} (hn : n ∈ resFullSupport δ N) :
    resPsi δ N n / Real.sqrt (n : ℝ) =
      sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p / Real.sqrt (p : ℝ)
        else 0) n := by
  obtain ⟨hn_sq, _⟩ := mem_resFullSupport_iff.mp hn
  have hn_eq : ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.prod_primeFactors_of_squarefree hn_sq
  have hsqrt : Real.sqrt (n : ℝ) = ∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ) := by
    rw [← hn_eq, prod_sqrt_natCast]
  rw [resPsi_def, sqfreeMultR_def, ite_eq_left hn_sq, sqfreeMultR_def, ite_eq_left hn_sq, hsqrt,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

/-- Multiplicative representation of $\psi(l)\sqrt{l}$ on `resFullSupport`. -/
theorem resPsi_mul_sqrt_eq_sqfreeMultR (δ N : ℝ) {l : ℕ} (hl : l ∈ resFullSupport δ N) :
    resPsi δ N l * Real.sqrt (l : ℝ) =
      sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p * Real.sqrt (p : ℝ)
        else 0) l := by
  obtain ⟨hl_sq, _⟩ := mem_resFullSupport_iff.mp hl
  have hl_eq : ((∏ p ∈ l.primeFactors, p : ℕ) : ℝ) = (l : ℝ) := by
    exact_mod_cast Nat.prod_primeFactors_of_squarefree hl_sq
  have hsqrt : Real.sqrt (l : ℝ) = ∏ p ∈ l.primeFactors, Real.sqrt (p : ℝ) := by
    rw [← hl_eq, prod_sqrt_natCast]
  rw [resPsi_def, sqfreeMultR_def, ite_eq_left hl_sq, sqfreeMultR_def, ite_eq_left hl_sq, hsqrt,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

private lemma resPsi_sq_eq_sqfreeMultR (δ N : ℝ) (m : ℕ) :
    (resPsi δ N m) ^ 2 =
      sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then (resPrimeWeight N p) ^ 2 else 0) m := by
  by_cases hm : Squarefree m
  · rw [resPsi_def, sqfreeMultR_def, ite_eq_left hm, sqfreeMultR_def, ite_eq_left hm,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  · rw [resPsi_eq_zero_of_not_squarefree δ N hm, sqfreeMultR_eq_zero_of_not_squarefree _ hm,
      zero_pow two_ne_zero]

/-- Finite Euler product identity for the resonator denominator $\sum_{m} \psi(m)^2$. -/
theorem sum_resFullSupport_resPsi_sq_eq_prod (δ N : ℝ) :
    ∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2 =
      ∏ p ∈ resPrimes δ N, (1 + (resPrimeWeight N p) ^ 2) := by
  have hsum : ∑ m ∈ resFullSupport δ N, (resPsi δ N m) ^ 2 =
      ∑ m ∈ sqfreeNumbersOfPrimes (resPrimes δ N),
        sqfreeMultR (fun p ↦ if p ∈ resPrimes δ N then (resPrimeWeight N p) ^ 2 else 0) m :=
    Finset.sum_congr rfl fun m _ ↦ resPsi_sq_eq_sqfreeMultR δ N m
  rw [hsum, sum_sqfreeNumbersOfPrimes_sqfreeMultR (fun _ hp ↦ prime_of_mem_resPrimes hp)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [ite_eq_left hp]

/-- Finite Euler product identity for the resonator numerator
$\sum_{n} \frac{\psi(n)}{\sqrt{n}} \sum_{l \mid n} \psi(l) \sqrt{l}$. -/
theorem sum_resFullSupport_numerator_eq_prod (δ N : ℝ) :
    ∑ n ∈ resFullSupport δ N,
      (resPsi δ N n / Real.sqrt (n : ℝ)) *
        ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ) =
      ∏ p ∈ resPrimes δ N,
        (1 + (resPrimeWeight N p) ^ 2 + resPrimeWeight N p / Real.sqrt (p : ℝ)) := by
  let u : ℕ → ℝ := fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p / Real.sqrt (p : ℝ) else 0
  let v : ℕ → ℝ := fun p ↦ if p ∈ resPrimes δ N then resPrimeWeight N p * Real.sqrt (p : ℝ) else 0
  have heq :
      ∑ n ∈ resFullSupport δ N,
        (resPsi δ N n / Real.sqrt (n : ℝ)) *
          ∑ l ∈ n.divisors, resPsi δ N l * Real.sqrt (l : ℝ) =
        ∑ n ∈ sqfreeNumbersOfPrimes (resPrimes δ N),
          sqfreeMultR u n * ∑ l ∈ n.divisors, sqfreeMultR v l := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [resPsi_div_sqrt_eq_sqfreeMultR δ N hn]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_dvd : l ∣ n := (Nat.mem_divisors.mp hl).1
    exact resPsi_mul_sqrt_eq_sqfreeMultR δ N (dvd_mem_resFullSupport hl_dvd hn)
  rw [heq, sum_sqfreeNumbersOfPrimes_mul_sum_divisors (fun _ hp ↦ prime_of_mem_resPrimes hp) u v]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (prime_of_mem_resPrimes hp).pos
  have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  simp only [u, v, ite_eq_left hp]
  field_simp

/-- Finite Euler product representation of `AnalyticNumberTheory.resQuotient`. -/
theorem resQuotient_eq_prod (a δ N : ℝ) :
    resQuotient a δ N =
      ∏ p ∈ resPrimes δ N,
        (1 + resPrimeWeight N p / (Real.sqrt (p : ℝ) * (1 + (resPrimeWeight N p) ^ 2))) := by
  rw [resQuotient_def, sum_resFullSupport_numerator_eq_prod, sum_resFullSupport_resPsi_sq_eq_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hden : 0 < 1 + (resPrimeWeight N p) ^ 2 := by positivity
  field_simp [hden.ne']

end PositivityAndEulerProducts

end AnalyticNumberTheory
