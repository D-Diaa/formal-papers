module

public import PaperLib.NumberTheory.SumTwoSquares.RepresentationCount
public import PaperLib.NumberTheory.SumTwoSquares.LandauSieve
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-!
# Halberstam--Richert Moment Bounds and Normal Order on Sums of Two Squares

Elementary multiplicative moment bounds, Chernoff exponential tail estimates, and normal-order
theorems for the prime-factor count `Nat.omegaOne`, the squareful multiplicity factor
`Nat.r2Factor`, and the representation count `Nat.r2` restricted to sums of two integer squares
`Nat.sumTwoSqSet`, all proved under standard Lean axioms in `namespace Nat`:

1. **Halberstam--Richert and Euler-product upper bounds**: for any nonnegative multiplicative
   function $g$ whose prime-power logarithmic weight satisfies a linear Chebyshev-type upper
   bound, $\sum_{1 \le n \le x} g(n) \le (1 + B)(x / \log x) \sum_{1 \le m \le x} g(m) / m$,
   together with the finite Euler-product upper bound for $\sum_{1 \le m \le N} g(m) / m$.
2. **Mean value of `Nat.r2Factor` and moments of `Nat.omegaOne` on $S_2$**:
   $\sum_{n \le x,\, n \in S_2} \mathrm{r}_2\text{-factor}(n) \le C x / \sqrt{\log x}$ and, for
   every $y > 0$,
   $\sum_{n \le x,\, n \in S_2} y^{\omega_1(n)} \le C_y x (\log x)^{(y - 2)/2}$.
3. **Chernoff exponential tail bounds**: sharp upper and lower large-deviation bounds for
   $\omega_1(n)$ on $S_2 \cap [1, x]$ with quantitative $(\log x)^{-\delta}$ and geometric decay
   factors.
4. **Normal order on $S_2$**: relative zero-density concentration for $\omega_1(n)$ around
   $\frac{1}{2}\log\log n$, upper control of `Nat.r2Factor` below $(\log n)^\varepsilon$,
   concentration for $\log r_2(n)$ around $\frac{\log 2}{2}\log\log n$, and full-density
   diagonalized convergence along subsets $S \subseteq S_2$.

## Main declarations

- `Nat.sum_Icc_le_mul_div_log_mul_sum_div`, `Nat.sum_Icc_div_le_prod_primesLE`.
- `Nat.exists_sum_r2Factor_le`, `Nat.exists_sum_rpow_omegaOne_le`.
- `Nat.exists_card_omegaOne_ge_le_rpow`, `Nat.exists_card_omegaOne_ge_le`,
  `Nat.exists_card_omegaOne_le_le_rpow`.
- `Nat.hasZeroDensityIn_omegaOne_sub_half_log_log`, `Nat.hasZeroDensityIn_r2Factor_ge`,
  `Nat.hasZeroDensityIn_log_r2_sub_normal_order`,
  `Nat.exists_hasFullDensityIn_omegaOne_tendsto`,
  `Nat.exists_hasFullDensityIn_log_r2_tendsto`.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Section 1: General Halberstam--Richert and Euler-Product Upper Bounds -/

private lemma prod_primeFactors_pow_eq_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma log_eq_sum_primeFactors {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast prod_primeFactors_pow_eq_self hn
  rw [← hprod, Real.log_prod]
  · exact sum_congr rfl fun p _ ↦ Real.log_pow _ _
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)

private lemma map_prod_of_coprime {ι : Type*} {g : ℕ → ℝ}
    (hg_one : g 1 = 1) (hg_mul : ∀ {a b}, Nat.Coprime a b → g (a * b) = g a * g b)
    (s : Finset ι) (f : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    g (∏ i ∈ s, f i) = ∏ i ∈ s, g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hg_one
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat, hg_mul]
    · rw [ih fun i hi j hj hij ↦ hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij]
    · exact Nat.Coprime.prod_right fun j hj ↦
        hcop a (mem_insert_self a t) j (mem_insert_of_mem hj) fun h ↦ hat (h ▸ hj)

/-- Halberstam--Richert upper bound for a nonnegative multiplicative function `g`: if the
prime-power logarithmic weight satisfies a uniform linear upper bound `≤ B * u` for all `u ≥ 1`,
then `∑_{1 ≤ n ≤ x} g(n) ≤ (1 + B) * (x / log x) * ∑_{1 ≤ m ≤ x} g(m) / m` for all `x ≥ 2`. -/
theorem sum_Icc_le_mul_div_log_mul_sum_div {g : ℕ → ℝ} {B : ℝ}
    (hg_nn : ∀ n, 0 ≤ g n) (hg_mul : ∀ {a b}, Nat.Coprime a b → g (a * b) = g a * g b)
    (hprime : ∀ u : ℝ, 1 ≤ u →
      ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
        g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ)) ≤ B * u)
    {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤
      (1 + B) * (x / Real.log x) * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsplit : (∑ n ∈ Icc 1 ⌊x⌋₊, g n) * Real.log x =
      (∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (x / (n : ℝ))) +
        ∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (n : ℝ) := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hn).1; omega)
    rw [Real.log_div hx0.ne' hn0]; ring
  have hterm1 : ∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (x / (n : ℝ)) ≤
      x * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hn).1; omega)
    have hlog_le : Real.log (x / (n : ℝ)) ≤ x / (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (_root_.div_pos hx0 hn_pos)]
    calc g n * Real.log (x / (n : ℝ))
        ≤ g n * (x / (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_le (hg_nn n)
      _ = x * (g n / (n : ℝ)) := by ring
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 1 ⌊x⌋₊).sigma fun n ↦ n.primeFactors
  let T : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (Icc 1 ⌊x⌋₊).sigma fun m ↦
      (Nat.primesLE ⌊x / (m : ℝ)⌋₊).sigma fun p ↦ Icc 1 (Nat.log p ⌊x / (m : ℝ)⌋₊)
  let Φ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    fun s ↦ ⟨s.1 / s.2 ^ s.1.factorization s.2, ⟨s.2, s.1.factorization s.2⟩⟩
  let F : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℝ :=
    fun t ↦ g t.1 * (g (t.2.1 ^ t.2.2) * ((t.2.2 : ℝ) * Real.log (t.2.1 : ℝ)))
  have hterm2_eq : ∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (n : ℝ) = ∑ s ∈ S, F (Φ s) := by
    rw [sum_sigma]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [log_eq_sum_primeFactors hn0, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hmul_eq : (n / p ^ n.factorization p) * p ^ n.factorization p = n :=
      Nat.div_mul_cancel (Nat.ordProj_dvd n p)
    have hcop : Nat.Coprime (n / p ^ n.factorization p) (p ^ n.factorization p) :=
      ((Nat.coprime_ordCompl hp_prime hn0).pow_left _).symm
    have hg_eq : g n = g (n / p ^ n.factorization p) * g (p ^ n.factorization p) :=
      (congrArg g hmul_eq.symm).trans (hg_mul hcop)
    dsimp only [F, Φ]
    rw [hg_eq]; ring
  have hΦ_maps : ∀ s ∈ S, Φ s ∈ T := by
    intro s hs
    rcases mem_sigma.mp hs with ⟨hn, hp⟩
    rcases mem_Icc.mp hn with ⟨hn1, hnx⟩
    have hs1_ne : s.1 ≠ 0 := by omega
    have hp_prime : s.2.Prime := Nat.prime_of_mem_primeFactors hp
    set k := s.1.factorization s.2
    set m := s.1 / s.2 ^ k
    have hmul_eq : m * s.2 ^ k = s.1 := Nat.div_mul_cancel (Nat.ordProj_dvd s.1 s.2)
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
      (by rwa [Nat.support_factorization]))
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0, zero_mul] at hmul_eq; exact hs1_ne hmul_eq.symm
    have hmx : m ≤ ⌊x⌋₊ := le_trans (Nat.div_le_self _ _) hnx
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : s.2 ^ k ≤ ⌊x / (m : ℝ)⌋₊ := by
      refine Nat.le_floor ((le_div_iff₀ hm_pos).mpr ?_)
      have hcast : ((s.2 ^ k : ℕ) : ℝ) * (m : ℝ) = (s.1 : ℝ) := by
        exact_mod_cast (mul_comm (s.2 ^ k) m ▸ hmul_eq)
      rw [hcast]; exact (Nat.le_floor_iff hx0.le).mp hnx
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm1, hmx⟩, mem_sigma.mpr ⟨?_, mem_Icc.mpr ⟨hk1, ?_⟩⟩⟩
    · exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_self_pow (by omega) s.2) hpow_le, hp_prime⟩
    · exact Nat.le_log_of_pow_le hp_prime.one_lt hpow_le
  have hΦ_inj : Set.InjOn Φ S := by
    rintro ⟨n₁, p₁⟩ _ ⟨n₂, p₂⟩ _ hEq
    dsimp only [Φ] at hEq
    have hm_eq : n₁ / p₁ ^ n₁.factorization p₁ = n₂ / p₂ ^ n₂.factorization p₂ :=
      congrArg Sigma.fst hEq
    have hp_eq : p₁ = p₂ := congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ t.2.1) hEq
    have hk_eq : n₁.factorization p₁ = n₂.factorization p₂ :=
      congrArg (fun t : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦ t.2.2) hEq
    have hn_eq : n₁ = n₂ := by
      calc n₁ = (n₁ / p₁ ^ n₁.factorization p₁) * p₁ ^ n₁.factorization p₁ :=
            (Nat.div_mul_cancel (Nat.ordProj_dvd n₁ p₁)).symm
        _ = (n₂ / p₂ ^ n₂.factorization p₂) * p₂ ^ n₂.factorization p₂ := by
            rw [hm_eq, hk_eq, hp_eq]
        _ = n₂ := Nat.div_mul_cancel (Nat.ordProj_dvd n₂ p₂)
    subst hn_eq hp_eq; rfl
  have hF_nn : ∀ t ∈ T, 0 ≤ F t := by
    intro t ht
    rcases mem_sigma.mp ht with ⟨_, ht2⟩
    rcases mem_sigma.mp ht2 with ⟨hp, _⟩
    have hp1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact mul_nonneg (hg_nn _) (mul_nonneg (hg_nn _)
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)))
  have hterm2 : ∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (n : ℝ) ≤
      B * x * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) := by
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, g n * Real.log (n : ℝ)
        = ∑ t ∈ S.image Φ, F t := by rw [hterm2_eq, sum_image hΦ_inj]
      _ ≤ ∑ t ∈ T, F t := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr hΦ_maps) fun t ht _ ↦ hF_nn t ht
      _ = ∑ m ∈ Icc 1 ⌊x⌋₊, g m *
            ∑ p ∈ Nat.primesLE ⌊x / (m : ℝ)⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊x / (m : ℝ)⌋₊),
              g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ)) := by
          simp only [T, F, sum_sigma, mul_sum]
      _ ≤ ∑ m ∈ Icc 1 ⌊x⌋₊, g m * (B * (x / (m : ℝ))) := by
          refine sum_le_sum fun m hm ↦ ?_
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (mem_Icc.mp hm).1; omega)
          have hu : 1 ≤ x / (m : ℝ) :=
            (one_le_div hm_pos).mpr ((Nat.le_floor_iff hx0.le).mp (mem_Icc.mp hm).2)
          exact mul_le_mul_of_nonneg_left (hprime (x / (m : ℝ)) hu) (hg_nn m)
      _ = B * x * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
  have hdiv := (le_div_iff₀ hlogx).mpr (show (∑ n ∈ Icc 1 ⌊x⌋₊, g n) * Real.log x ≤
      (1 + B) * x * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) by rw [hsplit]; linarith)
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, g n
      ≤ (1 + B) * x * (∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ)) / Real.log x := hdiv
    _ = (1 + B) * (x / Real.log x) * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) := by ring

/-- Finite Euler-product upper bound for a nonnegative multiplicative function `g` with `g 1 = 1`:
`∑_{1 ≤ m ≤ N} g(m) / m ≤ ∏_{p ≤ N} (1 + ∑_{1 ≤ k ≤ log_p N} g(p^k) / p^k)`. -/
theorem sum_Icc_div_le_prod_primesLE {g : ℕ → ℝ}
    (hg_one : g 1 = 1) (hg_nn : ∀ n, 0 ≤ g n)
    (hg_mul : ∀ {a b}, Nat.Coprime a b → g (a * b) = g a * g b)
    (N : ℕ) :
    ∑ m ∈ Icc 1 N, g m / (m : ℝ) ≤
      ∏ p ∈ Nat.primesLE N, (1 + ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k)) := by
  let P := Nat.primesLE N
  let s : ℕ → Finset ℕ := fun p ↦ Icc 0 (Nat.log p N)
  have hfactor : ∀ p ∈ P,
      1 + ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k) =
        ∑ k ∈ s p, g (p ^ k) / ((p : ℝ) ^ k) := by
    intro p _
    have hs : s p = insert 0 (Icc 1 (Nat.log p N)) := by
      ext k; simp only [s, mem_Icc, mem_insert]; omega
    rw [hs, sum_insert (by simp), pow_zero, pow_zero, hg_one, div_one]
  rw [prod_congr rfl hfactor, Finset.prod_sum]
  let Φ : ℕ → (∀ p ∈ P, ℕ) := fun m p _ ↦ m.factorization p
  let G : (∀ p ∈ P, ℕ) → ℝ :=
    fun f ↦ ∏ p ∈ P.attach, g (p.1 ^ f p.1 p.2) / ((p.1 : ℝ) ^ f p.1 p.2)
  have hΦ_maps : ∀ m ∈ Icc 1 N, Φ m ∈ P.pi s := by
    intro m hm
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    refine mem_pi.mpr fun p hp ↦ mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact Nat.le_log_of_pow_le hp_prime.one_lt
      (le_trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)) hmN)
  have hΦ_inj : Set.InjOn Φ (Icc 1 N) := by
    intro m₁ hm₁ m₂ hm₂ hEq
    rcases mem_Icc.mp hm₁ with ⟨hm₁1, hm₁N⟩
    rcases mem_Icc.mp hm₂ with ⟨hm₂1, hm₂N⟩
    refine Nat.factorization_inj (show m₁ ≠ 0 by omega) (show m₂ ≠ 0 by omega) ?_
    ext p
    by_cases hp : p.Prime
    · by_cases hpN : p ≤ N
      · exact congrFun (congrFun hEq p) (Nat.mem_primesLE.mpr ⟨hpN, hp⟩)
      · rw [Nat.factorization_eq_zero_of_not_dvd fun hd ↦
              hpN (le_trans (Nat.le_of_dvd (by omega) hd) hm₁N),
            Nat.factorization_eq_zero_of_not_dvd fun hd ↦
              hpN (le_trans (Nat.le_of_dvd (by omega) hd) hm₂N)]
    · rw [Nat.factorization_eq_zero_of_not_prime m₁ hp,
        Nat.factorization_eq_zero_of_not_prime m₂ hp]
  have hval : ∀ m ∈ Icc 1 N, g m / (m : ℝ) = G (Φ m) := by
    intro m hm
    rcases mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hm0 : m ≠ 0 := by omega
    have hsub : m.primeFactors ⊆ P := fun p hp ↦
      Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        hmN, Nat.prime_of_mem_primeFactors hp⟩
    have hprod_eq : G (Φ m) =
        ∏ p ∈ m.primeFactors, g (p ^ m.factorization p) / ((p : ℝ) ^ m.factorization p) := by
      dsimp only [G, Φ]
      rw [prod_attach P fun p ↦ g (p ^ m.factorization p) / ((p : ℝ) ^ m.factorization p)]
      symm
      refine prod_subset hsub fun p _ hpnot ↦ ?_
      have hfz : m.factorization p = 0 := by
        by_contra hne
        exact hpnot (by rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
      rw [hfz, pow_zero, pow_zero, hg_one, div_one]
    rw [hprod_eq, prod_div_distrib]
    have hnum : ∏ p ∈ m.primeFactors, g (p ^ m.factorization p) = g m := by
      rw [← map_prod_of_coprime hg_one hg_mul m.primeFactors (fun p ↦ p ^ m.factorization p)]
      · rw [prod_primeFactors_pow_eq_self hm0]
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
    have hden : ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) = (m : ℝ) := by
      exact_mod_cast prod_primeFactors_pow_eq_self hm0
    rw [hnum, hden]
  calc ∑ m ∈ Icc 1 N, g m / (m : ℝ)
      = ∑ f ∈ (Icc 1 N).image Φ, G f := by rw [sum_congr rfl hval, sum_image hΦ_inj]
    _ ≤ ∑ f ∈ P.pi s, G f := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hΦ_maps)
        fun f _ _ ↦ prod_nonneg fun p _ ↦ div_nonneg (hg_nn _) (pow_nonneg (Nat.cast_nonneg _) _)

/-! ### Section 2: Prime-Power Log-Weight and Telescoping Bounds -/

private lemma sum_Icc_inv_mul_pred_le (N : ℕ) :
    ∑ k ∈ Icc 2 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  have htel : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Icc 2 M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsub : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsub, sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one]; ring
  rcases le_or_gt 1 N with hN | hN
  · have hrew : ∑ k ∈ Icc 2 N, 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
        ∑ k ∈ Icc 2 N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
      sum_congr rfl fun k hk ↦ by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
        field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hrew, htel N hN]
    linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · have : Icc 2 N = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [this, sum_empty]; norm_num

private lemma sum_primesLE_inv_mul_pred_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Icc 2 N := fun p hp ↦ by
    rcases Nat.mem_primesLE.mp hp with ⟨hpN, hpp⟩
    exact mem_Icc.mpr ⟨hpp.two_le, hpN⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_)
    (sum_Icc_inv_mul_pred_le N)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
  have h1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  positivity

private lemma sum_Icc_one_pow_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Icc 1 K, r ^ k ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have htel : (1 - r) * ∑ k ∈ Icc 1 K, r ^ k = r - r ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ m ih =>
      have hs : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hs, sum_insert (by simp), mul_add, ih]; ring
  rw [le_div_iff₀ h1r, mul_comm, htel]
  linarith [pow_nonneg hr0 (K + 1)]

private lemma sum_Icc_two_pow_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Icc 2 K, r ^ k ≤ r ^ 2 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have htel : (1 - r) * ∑ k ∈ Icc 2 K, r ^ k ≤ r ^ 2 := by
    rcases le_or_gt 2 K with hK | hK
    · have heq : (1 - r) * ∑ k ∈ Icc 2 K, r ^ k = r ^ 2 - r ^ (K + 1) := by
        induction K, hK using Nat.le_induction with
        | base => simp; ring
        | succ m hm ih =>
          have hs : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hs, sum_insert (by simp), mul_add, ih]; ring
      rw [heq]; linarith [pow_nonneg hr0 (K + 1)]
    · have : Icc 2 K = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty, mul_zero]; positivity
  rw [le_div_iff₀ h1r, mul_comm]; exact htel

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_three]
  have h2 : 1 < Real.log ((2 : ℝ) ^ 2) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_pow] at h2; norm_num at h2; linarith

private lemma succ_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc m + 1 + 1 ≤ 2 * (m + 1) := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma sum_primesLE_sum_Icc_sq_mul_log_le {u : ℝ} (hu : 1 ≤ u) :
    ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
      ((k : ℝ) ^ 2) * Real.log (p : ℝ) ≤ 866 * u := by
  have hu0 : (0 : ℝ) < u := by linarith
  have hfl0 : ⌊u⌋₊ ≠ 0 := (Nat.floor_pos.mpr hu).ne'
  have hsplit : ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
      ((k : ℝ) ^ 2) * Real.log (p : ℝ) =
      (∑ p ∈ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ)) +
        ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊),
          ((k : ℝ) ^ 2) * Real.log (p : ℝ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp ↦ ?_
    rcases Nat.mem_primesLE.mp hp with ⟨hp_le, hp_prime⟩
    have hlog1 : 1 ≤ Nat.log p ⌊u⌋₊ :=
      Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
    have hIcc : Icc 1 (Nat.log p ⌊u⌋₊) = insert 1 (Icc 2 (Nat.log p ⌊u⌋₊)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]; simp
  have htheta : ∑ p ∈ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ) ≤ 2 * u := by
    rw [← Chebyshev.theta_eq_sum_primesLE u]
    have h1 := Chebyshev.theta_le_log4_mul_x hu0.le
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at *; linarith
    nlinarith
  let Q := (Nat.primesLE ⌊u⌋₊).filter fun p ↦ 2 ≤ Nat.log p ⌊u⌋₊
  have hQ_eq : ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊),
      ((k : ℝ) ^ 2) * Real.log (p : ℝ) =
      ∑ p ∈ Q, ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊), ((k : ℝ) ^ 2) * Real.log (p : ℝ) := by
    symm
    refine sum_subset (filter_subset _ _) fun p hp hpQ ↦ ?_
    have hlt : ¬ (2 ≤ Nat.log p ⌊u⌋₊) := fun h ↦ hpQ (mem_filter.mpr ⟨hp, h⟩)
    have hempty : Icc 2 (Nat.log p ⌊u⌋₊) = ∅ := by
      ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hempty, sum_empty]
  have hQ_card : (Q.card : ℝ) ≤ Real.sqrt u := by
    have hsub : Q ⊆ Icc 1 (Nat.sqrt ⌊u⌋₊) := fun p hp ↦ by
      rcases mem_filter.mp hp with ⟨hpP, hlog2⟩
      have hp_prime := (Nat.mem_primesLE.mp hpP).2
      have hsq : p * p ≤ ⌊u⌋₊ :=
        calc p * p = p ^ 2 := (sq p).symm
          _ ≤ p ^ Nat.log p ⌊u⌋₊ := Nat.pow_le_pow_right hp_prime.pos hlog2
          _ ≤ ⌊u⌋₊ := Nat.pow_log_le_self p hfl0
      exact mem_Icc.mpr ⟨hp_prime.one_lt.le, Nat.le_sqrt.mpr hsq⟩
    have hc1 : Q.card ≤ Nat.sqrt ⌊u⌋₊ := le_trans (card_le_card hsub) (by simp)
    have hsq_real : ((Nat.sqrt ⌊u⌋₊ : ℝ)) ^ 2 ≤ u :=
      calc ((Nat.sqrt ⌊u⌋₊ : ℝ)) ^ 2 = ((Nat.sqrt ⌊u⌋₊ * Nat.sqrt ⌊u⌋₊ : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le ⌊u⌋₊
        _ ≤ u := Nat.floor_le hu0.le
    exact le_trans (by exact_mod_cast hc1) (Real.le_sqrt_of_sq_le hsq_real)
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hQ_inner : ∀ p ∈ Q,
      ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊), ((k : ℝ) ^ 2) * Real.log (p : ℝ) ≤
        4 * (Real.log u) ^ 3 := by
    intro p hp
    have hp_prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hlogp_le : (Nat.log p ⌊u⌋₊ : ℝ) ≤ 2 * Real.log u := by
      have hpow : ((2 : ℝ) ^ Nat.log p ⌊u⌋₊) ≤ u := by
        have hnat : 2 ^ Nat.log p ⌊u⌋₊ ≤ ⌊u⌋₊ :=
          le_trans (Nat.pow_le_pow_left hp_prime.two_le _) (Nat.pow_log_le_self p hfl0)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hu0.le)
      have h3 : (Nat.log p ⌊u⌋₊ : ℝ) * Real.log 2 ≤ Real.log u := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
      nlinarith [half_lt_log_two]
    have hterm : ∀ k ∈ Icc 2 (Nat.log p ⌊u⌋₊),
        ((k : ℝ) ^ 2) * Real.log (p : ℝ) ≤ 2 * (Real.log u) ^ 2 := fun k hk ↦ by
      have hk_le : k ≤ Nat.log p ⌊u⌋₊ := (mem_Icc.mp hk).2
      have hk_real : (k : ℝ) ≤ 2 * Real.log u := le_trans (by exact_mod_cast hk_le) hlogp_le
      have hpk_le : ((p : ℝ) ^ k) ≤ u := by
        have hnat : p ^ k ≤ ⌊u⌋₊ :=
          le_trans (Nat.pow_le_pow_right hp_prime.pos hk_le) (Nat.pow_log_le_self p hfl0)
        exact le_trans (by exact_mod_cast hnat) (Nat.floor_le hu0.le)
      have hklogp : (k : ℝ) * Real.log (p : ℝ) ≤ Real.log u := by
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_prime.pos) k) hpk_le
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      calc ((k : ℝ) ^ 2) * Real.log (p : ℝ) = (k : ℝ) * ((k : ℝ) * Real.log (p : ℝ)) := by ring
        _ ≤ (2 * Real.log u) * Real.log u :=
            mul_le_mul hk_real hklogp (mul_nonneg (Nat.cast_nonneg k) hlogp_nn) (by linarith)
        _ = 2 * (Real.log u) ^ 2 := by ring
    calc ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊), ((k : ℝ) ^ 2) * Real.log (p : ℝ)
        ≤ ((Icc 2 (Nat.log p ⌊u⌋₊)).card : ℝ) * (2 * (Real.log u) ^ 2) := by
          simpa using sum_le_sum hterm
      _ ≤ (Nat.log p ⌊u⌋₊ : ℝ) * (2 * (Real.log u) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show (Icc 2 (Nat.log p ⌊u⌋₊)).card ≤ Nat.log p ⌊u⌋₊ by
            simp only [Nat.card_Icc]; omega)
      _ ≤ (2 * Real.log u) * (2 * (Real.log u) ^ 2) :=
          mul_le_mul_of_nonneg_right hlogp_le (by positivity)
      _ = 4 * (Real.log u) ^ 3 := by ring
  have hlog_cube : (Real.log u) ^ 3 ≤ 216 * Real.sqrt u := by
    have h6 : Real.log u ≤ 6 * u ^ ((1 : ℝ) / 6) := by
      have hsub := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 ((1 : ℝ) / 6))
      rw [Real.log_rpow hu0] at hsub; linarith
    have hrpow : (u ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      norm_num; exact (Real.sqrt_eq_rpow u).symm
    calc (Real.log u) ^ 3 ≤ (6 * u ^ ((1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ hlog_u_nn h6 3
      _ = 216 * (u ^ ((1 : ℝ) / 6)) ^ 3 := by ring
      _ = 216 * Real.sqrt u := by rw [hrpow]
  have hhigher : ∑ p ∈ Q, ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊),
      ((k : ℝ) ^ 2) * Real.log (p : ℝ) ≤ 864 * u :=
    calc ∑ p ∈ Q, ∑ k ∈ Icc 2 (Nat.log p ⌊u⌋₊), ((k : ℝ) ^ 2) * Real.log (p : ℝ)
        ≤ (Q.card : ℝ) * (4 * (Real.log u) ^ 3) := by simpa using sum_le_sum hQ_inner
      _ ≤ Real.sqrt u * (4 * (216 * Real.sqrt u)) :=
          mul_le_mul hQ_card (by linarith) (by positivity) (Real.sqrt_nonneg u)
      _ = 864 * (Real.sqrt u * Real.sqrt u) := by ring
      _ = 864 * u := by rw [Real.mul_self_sqrt hu0.le]
  rw [hsplit, hQ_eq]; linarith

/-! ### Section 3: Mean-Value Bound for `r2Factor` and Moments of `omegaOne` -/

private lemma isSumTwoSq_mul_iff_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    IsSumTwoSq (a * b) ↔ IsSumTwoSq a ∧ IsSumTwoSq b := by
  have hiff : ∀ n, n ≠ 0 → (IsSumTwoSq n ↔ 0 < r2Quarter n) := fun n hn ↦ by
    rw [← r2_pos_iff, ← four_mul_r2Quarter hn]; omega
  rw [hiff _ (mul_ne_zero ha hb), hiff _ ha, hiff _ hb, r2Quarter_mul_of_coprime ha hb hcop]
  constructor
  · intro h
    exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h,
      Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h⟩
  · rintro ⟨h1, h2⟩; exact Nat.mul_pos h1 h2

private lemma r2Factor_eq_r2Quarter_div {n : ℕ} (hn : n ≠ 0) :
    r2Factor n = (r2Quarter n : ℝ) / ((2 : ℝ) ^ omegaOne n) := by
  rw [r2Factor_def, ← four_mul_r2Quarter hn]; push_cast; field_simp

private lemma r2Factor_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    r2Factor (a * b) = r2Factor a * r2Factor b := by
  rw [r2Factor_eq_r2Quarter_div (mul_ne_zero ha hb), r2Factor_eq_r2Quarter_div ha,
    r2Factor_eq_r2Quarter_div hb, r2Quarter_mul_of_coprime ha hb hcop,
    omegaOne_mul_of_coprime ha hb hcop]
  push_cast; rw [pow_add]; ring

private lemma r2Factor_nonneg (n : ℕ) : 0 ≤ r2Factor n := by
  rw [r2Factor_def]; positivity

private lemma r2Factor_eq_zero_of_not_isSumTwoSq {n : ℕ} (hn : ¬ IsSumTwoSq n) :
    r2Factor n = 0 := by
  rw [r2Factor_def, r2_eq_zero_iff.mpr hn]; simp

private lemma prime_mod_four_cases {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p % 4 = 1 ∨ p % 4 = 3 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact Or.inl rfl
  · omega

private lemma prod_primesLE_exp_bound {f : ℕ → ℝ} {a b : ℝ} (N : ℕ)
    (hf_nn : ∀ p ∈ Nat.primesLE N, 0 ≤ f p)
    (h2 : 2 ∈ Nat.primesLE N → f 2 ≤ 2)
    (h1 : ∀ p ∈ Nat.primesLE N, p % 4 = 1 →
      f p ≤ Real.exp (a / (p : ℝ) + b / ((p : ℝ) * ((p : ℝ) - 1))))
    (h3 : ∀ p ∈ Nat.primesLE N, p % 4 = 3 →
      f p ≤ Real.exp (b / ((p : ℝ) * ((p : ℝ) - 1))))
    (hb : 0 ≤ b) :
    ∏ p ∈ Nat.primesLE N, f p ≤
      2 * Real.exp (a * (∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ))) + b) := by
  let g : ℕ → ℝ := fun p ↦
    if p = 2 then 2
    else Real.exp ((if p % 4 = 1 then a / (p : ℝ) else 0) + b / ((p : ℝ) * ((p : ℝ) - 1)))
  have hle : ∏ p ∈ Nat.primesLE N, f p ≤ ∏ p ∈ Nat.primesLE N, g p := by
    refine Finset.prod_le_prod₀ hf_nn fun p hp ↦ ?_
    dsimp only [g]
    rcases prime_mod_four_cases (Nat.mem_primesLE.mp hp).2 with rfl | hp1 | hp3
    · simpa using h2 hp
    · have hpne2 : p ≠ 2 := by omega
      simpa [hpne2, hp1] using h1 p hp hp1
    · have hpne2 : p ≠ 2 := by omega
      have hpne1 : p % 4 ≠ 1 := by omega
      simpa [hpne2, hpne1] using h3 p hp hp3
  let P_odd := (Nat.primesLE N).erase 2
  have hprod_g : ∏ p ∈ Nat.primesLE N, g p ≤
      2 * ∏ p ∈ P_odd,
        Real.exp ((if p % 4 = 1 then a / (p : ℝ) else 0) + b / ((p : ℝ) * ((p : ℝ) - 1))) := by
    by_cases h2in : 2 ∈ Nat.primesLE N
    · rw [← mul_prod_erase (Nat.primesLE N) g h2in, show g 2 = 2 by simp [g]]
      refine mul_le_mul_of_nonneg_left (le_of_eq (prod_congr rfl fun p hp ↦ ?_)) (by norm_num)
      simp [g, (mem_erase.mp hp).1]
    · have hge : ∏ p ∈ Nat.primesLE N, g p =
          ∏ p ∈ P_odd, Real.exp ((if p % 4 = 1 then a / (p : ℝ) else 0) +
            b / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [show P_odd = Nat.primesLE N from erase_eq_of_notMem h2in]
        exact prod_congr rfl fun p hp ↦ by simp [g, show p ≠ 2 from fun h ↦ h2in (h ▸ hp)]
      rw [hge]
      have hpos : 0 ≤ ∏ p ∈ P_odd, Real.exp ((if p % 4 = 1 then a / (p : ℝ) else 0) +
          b / ((p : ℝ) * ((p : ℝ) - 1))) :=
        prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
      linarith
  have hexp_odd : ∏ p ∈ P_odd,
      Real.exp ((if p % 4 = 1 then a / (p : ℝ) else 0) + b / ((p : ℝ) * ((p : ℝ) - 1))) =
      Real.exp (a * (∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ))) +
        b * ∑ p ∈ P_odd, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Real.exp_sum, sum_add_distrib]
    congr 1
    have hsum1 : ∑ p ∈ P_odd, (if p % 4 = 1 then a / (p : ℝ) else 0) =
        a * ∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ)) := by
      rw [← sum_filter, mul_sum]
      have hf_eq : P_odd.filter (· % 4 = 1) = (Nat.primesLE N).filter (· % 4 = 1) := by
        ext p; simp only [P_odd, mem_filter, mem_erase]
        exact ⟨fun ⟨⟨_, hp⟩, hp1⟩ ↦ ⟨hp, hp1⟩, fun ⟨hp, hp1⟩ ↦ ⟨⟨by omega, hp⟩, hp1⟩⟩
      rw [hf_eq]; exact sum_congr rfl fun p _ ↦ by ring
    have hsum2 : ∑ p ∈ P_odd, b / ((p : ℝ) * ((p : ℝ) - 1)) =
        b * ∑ p ∈ P_odd, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring
    rw [hsum1, hsum2]
  have htail : ∑ p ∈ P_odd, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset 2 _) fun p hp _ ↦ ?_)
      (sum_primesLE_inv_mul_pred_le N)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  calc ∏ p ∈ Nat.primesLE N, f p
      ≤ ∏ p ∈ Nat.primesLE N, g p := hle
    _ ≤ 2 * Real.exp (a * (∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ))) +
          b * ∑ p ∈ P_odd, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        rw [← hexp_odd]; exact hprod_g
    _ ≤ 2 * Real.exp (a * (∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ))) + b) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)

private lemma exists_sum_Icc_of_prime_pow_bound {g : ℕ → ℝ} {a b M : ℝ}
    (hg_one : g 1 = 1) (hg_nn : ∀ n, 0 ≤ g n)
    (hg_mul : ∀ {u v}, Nat.Coprime u v → g (u * v) = g u * g v)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (hb1 : 1 ≤ b)
    (hwt : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → g (p ^ k) ≤ M * (k : ℝ))
    (h2 : ∀ k, 1 ≤ k → g (2 ^ k) ≤ 1)
    (h3 : ∀ {p k : ℕ}, p.Prime → p % 4 = 3 → 1 ≤ k → g (p ^ k) ≤ if Even k then 1 else 0)
    (h1 : ∀ {p N : ℕ}, p.Prime → p % 4 = 1 →
      ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k) ≤
        a / (p : ℝ) + b / ((p : ℝ) * ((p : ℝ) - 1))) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤ C * x * (Real.log x) ^ ((a - 2) / 2) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := exists_abs_sum_inv_primes_mod4_sub_half_log_log_le 1 (Or.inl rfl)
  have hprime_wt : ∀ u : ℝ, 1 ≤ u →
      ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
        g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ)) ≤ (M * 866) * u := by
    intro u hu
    have hle : ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
        g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ)) ≤
        M * ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
          ((k : ℝ) ^ 2) * Real.log (p : ℝ) := by
      rw [mul_sum]; refine sum_le_sum fun p hp ↦ ?_
      rw [mul_sum]; refine sum_le_sum fun k hk ↦ ?_
      have hp_prime := (Nat.mem_primesLE.mp hp).2
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
      calc g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ))
          ≤ (M * (k : ℝ)) * ((k : ℝ) * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (hwt hp_prime (mem_Icc.mp hk).1)
              (mul_nonneg (Nat.cast_nonneg k) hlogp_nn)
        _ = M * (((k : ℝ) ^ 2) * Real.log (p : ℝ)) := by ring
    calc ∑ p ∈ Nat.primesLE ⌊u⌋₊, ∑ k ∈ Icc 1 (Nat.log p ⌊u⌋₊),
          g (p ^ k) * ((k : ℝ) * Real.log (p : ℝ))
        ≤ M * (866 * u) :=
          le_trans hle (mul_le_mul_of_nonneg_left (sum_primesLE_sum_Icc_sq_mul_log_le hu) hM)
      _ = (M * 866) * u := by ring
  have heuler : ∀ N : ℕ,
      ∏ p ∈ Nat.primesLE N, (1 + ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k)) ≤
        2 * Real.exp (a * (∑ p ∈ (Nat.primesLE N).filter (· % 4 = 1), (1 / (p : ℝ))) + b) := by
    intro N
    refine prod_primesLE_exp_bound (a := a) (b := b) N
      (fun p _ ↦ add_nonneg zero_le_one (sum_nonneg fun k _ ↦
        div_nonneg (hg_nn _) (pow_nonneg (Nat.cast_nonneg _) _))) ?_ ?_ ?_ (by linarith)
    · intro _
      have hsum : ∑ k ∈ Icc 1 (Nat.log 2 N), g (2 ^ k) / ((2 : ℝ) ^ k) ≤ 1 :=
        calc ∑ k ∈ Icc 1 (Nat.log 2 N), g (2 ^ k) / ((2 : ℝ) ^ k)
            ≤ ∑ k ∈ Icc 1 (Nat.log 2 N), ((1 / 2 : ℝ) ^ k) := sum_le_sum fun k hk ↦ by
              rw [one_div, inv_pow, ← one_div]
              exact div_le_div_of_nonneg_right (h2 k (mem_Icc.mp hk).1) (by positivity)
          _ ≤ (1 / 2 : ℝ) / (1 - 1 / 2) :=
              sum_Icc_one_pow_le_div (by norm_num) (by norm_num) _
          _ = 1 := by norm_num
      linarith
    · intro p hp hp1
      have := h1 (N := N) (Nat.mem_primesLE.mp hp).2 hp1
      linarith [Real.add_one_le_exp (a / (p : ℝ) + b / ((p : ℝ) * ((p : ℝ) - 1)))]
    · intro p hp hp3
      have hp_prime := (Nat.mem_primesLE.mp hp).2
      have hp3_le : (3 : ℝ) ≤ (p : ℝ) := by
        have := hp_prime.two_le; exact_mod_cast (by omega : 3 ≤ p)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hstep : ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k) ≤
          1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rcases eq_or_ne (Nat.log p N) 0 with h0 | hne0
        · have : Icc 1 (Nat.log p N) = ∅ := by rw [h0]; decide
          rw [this, sum_empty]
          have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        · have hIcc : Icc 1 (Nat.log p N) = insert 1 (Icc 2 (Nat.log p N)) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp)]
          have hk1 : g (p ^ 1) = 0 := by
            have hle0 : g (p ^ 1) ≤ 0 := by
              have hnot : ¬ Even 1 := by decide
              simpa [hnot] using h3 hp_prime hp3 le_rfl
            exact le_antisymm hle0 (hg_nn _)
          rw [hk1, zero_div, zero_add]
          calc ∑ k ∈ Icc 2 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k)
              ≤ ∑ k ∈ Icc 2 (Nat.log p N), (1 / (p : ℝ)) ^ k := sum_le_sum fun k hk ↦ by
                rw [one_div, inv_pow, ← one_div]
                refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp_pos.le k)
                have := h3 (k := k) hp_prime hp3 (by have := (mem_Icc.mp hk).1; omega)
                split_ifs at this <;> linarith
            _ ≤ (1 / (p : ℝ)) ^ 2 / (1 - 1 / (p : ℝ)) :=
                sum_Icc_two_pow_le_div (by positivity)
                  (by rw [div_lt_one hp_pos]; linarith) _
            _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]
      have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hle_b := div_le_div_of_nonneg_right hb1 hden.le
      linarith [Real.add_one_le_exp (b / ((p : ℝ) * ((p : ℝ) - 1)))]
  let E : ℝ := Real.exp (Real.exp 1)
  have hE2 : 2 ≤ E := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith [Real.exp_le_exp.mpr h1, Real.add_one_le_exp (1 : ℝ)]
  let C_big : ℝ := (1 + M * 866) * (2 * Real.exp (a * C₁ + b))
  have hbig : ∀ x : ℝ, E ≤ x →
      ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤ C_big * x * (Real.log x) ^ ((a - 2) / 2) := by
    intro x hx
    have hx2 : 2 ≤ x := le_trans hE2 hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have hmert := (abs_le.mp (hC₁ x hx)).2
    have hprod_le : ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) ≤
        (2 * Real.exp (a * C₁ + b)) * (Real.log x) ^ (a / 2) :=
      calc ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ)
          ≤ ∏ p ∈ Nat.primesLE ⌊x⌋₊,
              (1 + ∑ k ∈ Icc 1 (Nat.log p ⌊x⌋₊), g (p ^ k) / ((p : ℝ) ^ k)) :=
            sum_Icc_div_le_prod_primesLE hg_one hg_nn hg_mul ⌊x⌋₊
        _ ≤ 2 * Real.exp (a * (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (· % 4 = 1), (1 / (p : ℝ))) +
              b) := heuler ⌊x⌋₊
        _ ≤ 2 * Real.exp (a * ((1 / 2) * Real.log (Real.log x) + C₁) + b) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)
        _ = (2 * Real.exp (a * C₁ + b)) * Real.exp (Real.log (Real.log x) * (a / 2)) := by
            rw [show a * ((1 / 2) * Real.log (Real.log x) + C₁) + b =
              (a * C₁ + b) + Real.log (Real.log x) * (a / 2) by ring, Real.exp_add]; ring
        _ = (2 * Real.exp (a * C₁ + b)) * (Real.log x) ^ (a / 2) := by
            rw [Real.rpow_def_of_pos hlogx]
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, g n
        ≤ (1 + M * 866) * (x / Real.log x) * ∑ m ∈ Icc 1 ⌊x⌋₊, g m / (m : ℝ) :=
          sum_Icc_le_mul_div_log_mul_sum_div hg_nn hg_mul hprime_wt hx2
      _ ≤ (1 + M * 866) * (x / Real.log x) *
            ((2 * Real.exp (a * C₁ + b)) * (Real.log x) ^ (a / 2)) :=
          mul_le_mul_of_nonneg_left hprod_le (by
            have hx0 : (0 : ℝ) < x := by linarith
            positivity)
      _ = C_big * x * ((Real.log x) ^ (a / 2) / Real.log x) := by dsimp only [C_big]; ring
      _ = C_big * x * (Real.log x) ^ ((a - 2) / 2) := by
          have hrpow : (Real.log x) ^ (a / 2) / Real.log x = (Real.log x) ^ ((a - 2) / 2) :=
            calc (Real.log x) ^ (a / 2) / Real.log x
                = (Real.log x) ^ (a / 2) / (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = (Real.log x) ^ (a / 2 - 1) := (Real.rpow_sub hlogx _ _).symm
              _ = (Real.log x) ^ ((a - 2) / 2) := by congr 1; ring
          rw [hrpow]
  let e : ℝ := (a - 2) / 2
  let m_a : ℝ := min ((Real.log 2) ^ e) ((Real.log E) ^ e)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogE_pos : 0 < Real.log E := by rw [Real.log_exp]; exact Real.exp_pos 1
  have hm_pos : 0 < m_a := lt_min (Real.rpow_pos_of_pos hlog2_pos e)
    (Real.rpow_pos_of_pos hlogE_pos e)
  let C_small : ℝ := C_big * E * (Real.log E) ^ e / (2 * m_a)
  have hCbig_pos : 0 < C_big := by positivity
  refine ⟨max C_big C_small, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun x hx ↦ ?_⟩
  rcases le_or_gt E x with hEx | hxE
  · have h1 : 0 ≤ x * (Real.log x) ^ e :=
      mul_nonneg (by linarith) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) e).le
    have := hbig x hEx
    nlinarith [le_max_left C_big C_small]
  · have hleE : ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤ C_big * E * (Real.log E) ^ e :=
      le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxE.le))
        fun n _ _ ↦ hg_nn n) (hbig E le_rfl)
    have hrpow_ge : m_a ≤ (Real.log x) ^ e := by
      rcases le_or_gt 0 e with he0 | he0
      · exact le_trans (min_le_left _ _)
          (Real.rpow_le_rpow hlog2_pos.le (Real.log_le_log (by norm_num) hx) he0)
      · exact le_trans (min_le_right _ _)
          (Real.rpow_le_rpow_of_nonpos (Real.log_pos (by linarith))
            (Real.log_le_log (by linarith) hxE.le) he0.le)
    have hxm : 2 * m_a ≤ x * (Real.log x) ^ e := mul_le_mul hx hrpow_ge hm_pos.le (by linarith)
    have hCsmall_nn : 0 ≤ C_small := by
      have : 0 < (Real.log E) ^ e := Real.rpow_pos_of_pos hlogE_pos e
      positivity
    calc ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤ C_big * E * (Real.log E) ^ e := hleE
      _ = C_small * (2 * m_a) := by dsimp only [C_small]; field_simp [hm_pos.ne']
      _ ≤ C_small * (x * (Real.log x) ^ e) := mul_le_mul_of_nonneg_left hxm hCsmall_nn
      _ ≤ max C_big C_small * (x * (Real.log x) ^ e) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans (by positivity) hxm)
      _ = max C_big C_small * x * (Real.log x) ^ e := by ring

/-- Mean-value upper bound for the squareful multiplicity factor `Nat.r2Factor` on sums of two
squares: there exists `C > 0` such that `∑_{n ≤ x, n ∈ S₂} r2Factor n ≤ C * x / √(log x)` for
all `x ≥ 2`. -/
theorem exists_sum_r2Factor_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, r2Factor n ≤ C * x / Real.sqrt (Real.log x) := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else r2Factor n
  have hg_prime_pow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      g (p ^ k) = if p = 2 then 1 else if p % 4 = 1 then ((k : ℝ) + 1) / 2
        else if Even k then 1 else 0 := by
    intro p k hp hk
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [g, hne, ↓reduceIte, r2Factor_eq_r2Quarter_div hne]
    rw [r2Quarter_prime_pow hp k, omegaOne_prime_pow hp (by omega)]
    rcases prime_mod_four_cases hp with rfl | hp1 | hp3
    · norm_num
    · have hpne2 : p ≠ 2 := by omega
      simp [hpne2, hp1]
    · have hpne2 : p ≠ 2 := by omega
      have hpne1 : p % 4 ≠ 1 := by omega
      simp only [hpne2, ↓reduceIte, hpne1, pow_zero, div_one]
      split_ifs <;> norm_num
  obtain ⟨C, hCpos, hC⟩ := exists_sum_Icc_of_prime_pow_bound (g := g) (a := 1) (b := 4) (M := 1)
    (by simp [g, r2Factor_eq_r2Quarter_div one_ne_zero, r2Quarter_one, omegaOne_one])
    (fun n ↦ by dsimp only [g]; split_ifs <;> [exact le_rfl; exact r2Factor_nonneg n])
    (fun {u v} hcop ↦ by
      by_cases hu : u = 0
      · simp [g, hu]
      · by_cases hv : v = 0
        · simp [g, hv]
        · simp [g, hu, hv, mul_ne_zero hu hv, r2Factor_mul_of_coprime hu hv hcop])
    zero_le_one zero_le_one (by norm_num)
    (fun {p k} hp hk ↦ by
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [hg_prime_pow hp hk]; split_ifs <;> linarith)
    (fun k hk ↦ by rw [hg_prime_pow Nat.prime_two hk]; simp)
    (fun {p k} hp hp3 hk ↦ by
      rw [hg_prime_pow hp hk]
      have hpne2 : p ≠ 2 := by have := hp.two_le; omega
      have hpne1 : p % 4 ≠ 1 := by omega
      simp [hpne2, hpne1])
    (fun {p N} hp hp1 ↦ by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 5 ≤ p)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rcases eq_or_ne (Nat.log p N) 0 with h0 | hne0
      · have : Icc 1 (Nat.log p N) = ∅ := by rw [h0]; decide
        rw [this, sum_empty]
        have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · have hIcc : Icc 1 (Nat.log p N) = insert 1 (Icc 2 (Nat.log p N)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp)]
        have hpne2 : p ≠ 2 := by omega
        have hk1 : g (p ^ 1) / ((p : ℝ) ^ 1) = 1 / (p : ℝ) := by
          rw [hg_prime_pow hp le_rfl]; simp [hpne2, hp1]
        rw [hk1]
        have hge2 : ∑ k ∈ Icc 2 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k) ≤
            4 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hterm : ∀ k ∈ Icc 2 (Nat.log p N),
              g (p ^ k) / ((p : ℝ) ^ k) ≤ (1 / 2 : ℝ) * ((2 / (p : ℝ)) ^ k) := fun k hk ↦ by
            have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
            rw [hg_prime_pow hp (by omega)]; simp only [hpne2, ↓reduceIte, hp1, div_pow]
            have h2k : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast succ_le_two_pow hk2
            have h1 := div_le_div_of_nonneg_right
              (div_le_div_of_nonneg_right h2k (by norm_num : (0 : ℝ) ≤ 2)) (pow_nonneg hp_pos.le k)
            linarith [show ((2 : ℝ) ^ k / 2) / (p : ℝ) ^ k =
              (1 / 2 : ℝ) * ((2 : ℝ) ^ k / (p : ℝ) ^ k) by ring]
          calc ∑ k ∈ Icc 2 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k)
              ≤ (1 / 2 : ℝ) * ∑ k ∈ Icc 2 (Nat.log p N), (2 / (p : ℝ)) ^ k := by
                rw [mul_sum]; exact sum_le_sum hterm
            _ ≤ (1 / 2 : ℝ) * ((2 / (p : ℝ)) ^ 2 / (1 - 2 / (p : ℝ))) :=
                mul_le_mul_of_nonneg_left (sum_Icc_two_pow_le_div (by positivity)
                  (by rw [div_lt_one hp_pos]; linarith) _) (by norm_num)
            _ = 2 / ((p : ℝ) * ((p : ℝ) - 2)) := by
                field_simp [hp_pos.ne', show (p : ℝ) - 2 ≠ 0 by linarith]
            _ ≤ 4 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
        linarith)
  refine ⟨C, hCpos, fun x hx ↦ ?_⟩
  have hsum_eq : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, r2Factor n = ∑ n ∈ Icc 1 ⌊x⌋₊, g n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp only [g, hn0, ↓reduceIte]
    split_ifs with h
    · rfl
    · exact (r2Factor_eq_zero_of_not_isSumTwoSq h).symm
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [hsum_eq]
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, g n ≤ C * x * (Real.log x) ^ (((1 : ℝ) - 2) / 2) := hC x hx
    _ = C * x / Real.sqrt (Real.log x) := by
        rw [show ((1 : ℝ) - 2) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hlogx.le,
          ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Multiplicative moment upper bound for `y ^ omegaOne n` on sums of two squares: for every
`y > 0`, there exists `C > 0` such that
`∑_{n ≤ x, n ∈ S₂} y ^ omegaOne n ≤ C * x * (log x) ^ ((y - 2) / 2)` for all `x ≥ 2`. -/
theorem exists_sum_rpow_omegaOne_le {y : ℝ} (hy : 0 < y) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, y ^ omegaOne n ≤
        C * x * (Real.log x) ^ ((y - 2) / 2) := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if IsSumTwoSq n then y ^ omegaOne n else 0
  have hg_prime_pow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      g (p ^ k) = if p = 2 then 1 else if p % 4 = 1 then y else if Even k then 1 else 0 := by
    intro p k hp hk
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hiss : IsSumTwoSq (p ^ k) ↔ 0 < r2Quarter (p ^ k) := by
      rw [← r2_pos_iff, ← four_mul_r2Quarter hne]; omega
    simp only [g, hne, ↓reduceIte, hiss]
    rw [r2Quarter_prime_pow hp k, omegaOne_prime_pow hp (by omega)]
    rcases prime_mod_four_cases hp with rfl | hp1 | hp3
    · simp
    · have hpne2 : p ≠ 2 := by omega
      simp [hpne2, hp1]
    · have hpne2 : p ≠ 2 := by omega
      have hpne1 : p % 4 ≠ 1 := by omega
      by_cases hev : Even k <;> simp [hpne2, hpne1, hev]
  let M : ℝ := max 1 y
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C, hCpos, hC⟩ := exists_sum_Icc_of_prime_pow_bound (g := g) (a := y) (b := y + 1) (M := M)
    (by simp [g, isSumTwoSq_one, omegaOne_one])
    (fun n ↦ by
      dsimp only [g]; split_ifs <;> [exact le_rfl; exact pow_nonneg hy.le _; exact le_rfl])
    (fun {u v} hcop ↦ by
      by_cases hu : u = 0
      · simp [g, hu]
      · by_cases hv : v = 0
        · simp [g, hv]
        · simp only [g, hu, hv, mul_ne_zero hu hv, ↓reduceIte,
            isSumTwoSq_mul_iff_of_coprime hu hv hcop]
          by_cases hsu : IsSumTwoSq u <;> by_cases hsv : IsSumTwoSq v <;>
            simp [hsu, hsv, omegaOne_mul_of_coprime hu hv hcop, pow_add])
    hM_pos.le hy.le (by linarith)
    (fun {p k} hp hk ↦ by
      have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hgM : g (p ^ k) ≤ M := by
        rw [hg_prime_pow hp hk]; split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact le_max_left _ _
        · exact hM_pos.le
      calc g (p ^ k) ≤ M * 1 := by linarith
        _ ≤ M * (k : ℝ) := mul_le_mul_of_nonneg_left hk_real hM_pos.le)
    (fun k hk ↦ by rw [hg_prime_pow Nat.prime_two hk]; simp)
    (fun {p k} hp hp3 hk ↦ by
      rw [hg_prime_pow hp hk]
      have hpne2 : p ≠ 2 := by have := hp.two_le; omega
      have hpne1 : p % 4 ≠ 1 := by omega
      simp [hpne2, hpne1])
    (fun {p N} hp hp1 ↦ by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by have := hp.two_le; exact_mod_cast (by omega : 5 ≤ p)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have heq : ∑ k ∈ Icc 1 (Nat.log p N), g (p ^ k) / ((p : ℝ) ^ k) =
          y * ∑ k ∈ Icc 1 (Nat.log p N), (1 / (p : ℝ)) ^ k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk ↦ ?_
        rw [hg_prime_pow hp (mem_Icc.mp hk).1]
        have hpne2 : p ≠ 2 := by omega
        simp only [hpne2, ↓reduceIte, hp1, one_div, inv_pow]; ring
      rw [heq]
      calc y * ∑ k ∈ Icc 1 (Nat.log p N), (1 / (p : ℝ)) ^ k
          ≤ y * ((1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_one_pow_le_div (by positivity)
              (by rw [div_lt_one hp_pos]; linarith) _) hy.le
        _ = y / (p : ℝ) + y / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp [hp_pos.ne', show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        _ ≤ y / (p : ℝ) + (y + 1) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hden : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
            linarith [div_le_div_of_nonneg_right (by linarith : y ≤ y + 1) hden.le])
  refine ⟨C, hCpos, fun x hx ↦ ?_⟩
  have hsum_eq : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, y ^ omegaOne n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, g n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simp [g, hn0]
  rw [hsum_eq]; exact hC x hx

/-! ### Section 4: Chernoff Exponential Tail Bounds on `sumTwoSqSet` -/

private lemma chernoff_exponent_pos {u : ℝ} (hu1 : -1 < u) (hu0 : u ≠ 0) :
    0 < ((1 + u) / 2) * Real.log (1 + u) - u / 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hinv_ne : (1 + u)⁻¹ ≠ 1 := fun h ↦ by
    have : 1 + u = 1 := by simpa using congrArg Inv.inv h
    exact hu0 (by linarith)
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1u) hinv_ne
  rw [Real.log_inv, show (1 + u)⁻¹ - 1 = -(u / (1 + u)) by field_simp [h1u.ne']; ring] at hlt
  have hmul := mul_lt_mul_of_pos_left (show u / (1 + u) < Real.log (1 + u) by linarith)
    (show 0 < (1 + u) / 2 by linarith)
  have hlhs : (1 + u) / 2 * (u / (1 + u)) = u / 2 := by field_simp [h1u.ne']
  linarith

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log x := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three hx)

/-- Exact Chernoff upper-tail bound for `Nat.omegaOne` on sums of two squares, keeping both the
negative power of `log x` and the geometric decay `(1 + 2 * η') ^ (-t)`. -/
theorem exists_card_omegaOne_ge_le_rpow {η' : ℝ} (hη' : 0 < η') :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ t : ℝ,
      (((Icc 1 ⌊x⌋₊).filter fun n ↦
          IsSumTwoSq n ∧
            (1 / 2 + η') * Real.log (Real.log x) + t ≤ (omegaOne n : ℝ)).card : ℝ) ≤
        C * (x / Real.sqrt (Real.log x)) *
          (Real.log x) ^ (-((1 / 2 + η') * Real.log (1 + 2 * η') - η')) *
          (1 + 2 * η') ^ (-t) := by
  let y : ℝ := 1 + 2 * η'
  have hy1 : 1 < y := by dsimp only [y]; linarith
  have hy0 : 0 < y := by linarith
  obtain ⟨C, hCpos, hC⟩ := exists_sum_rpow_omegaOne_le hy0
  refine ⟨C, hCpos, fun x hx t ↦ ?_⟩
  have hlogx0 : 0 < Real.log x := by linarith [one_lt_log_of_three_le hx]
  let F := (Icc 1 ⌊x⌋₊).filter fun n ↦
    IsSumTwoSq n ∧ (1 / 2 + η') * Real.log (Real.log x) + t ≤ (omegaOne n : ℝ)
  have hmarkov : (F.card : ℝ) * y ^ ((1 / 2 + η') * Real.log (Real.log x) + t) ≤
      C * x * (Real.log x) ^ ((y - 2) / 2) :=
    calc (F.card : ℝ) * y ^ ((1 / 2 + η') * Real.log (Real.log x) + t)
        = ∑ _n ∈ F, y ^ ((1 / 2 + η') * Real.log (Real.log x) + t) := by simp
      _ ≤ ∑ n ∈ F, y ^ omegaOne n := sum_le_sum fun n hn ↦ by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hy1.le (mem_filter.mp hn).2.2
      _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, y ^ omegaOne n :=
          sum_le_sum_of_subset_of_nonneg (fun n hn ↦
            mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
            fun _ _ _ ↦ pow_nonneg hy0.le _
      _ ≤ C * x * (Real.log x) ^ ((y - 2) / 2) := hC x (by linarith)
  have hden : y ^ ((1 / 2 + η') * Real.log (Real.log x) + t) =
      (Real.log x) ^ ((1 / 2 + η') * Real.log y) * y ^ t := by
    rw [Real.rpow_add hy0, Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hlogx0]
    congr 2; ring
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)).mpr hmarkov
  rw [hden] at hdiv
  have hlog_pow : (Real.log x) ^ ((y - 2) / 2) / (Real.log x) ^ ((1 / 2 + η') * Real.log y) =
      (Real.sqrt (Real.log x))⁻¹ * (Real.log x) ^ (-((1 / 2 + η') * Real.log y - η')) := by
    rw [← Real.rpow_sub hlogx0,
      show (y - 2) / 2 - (1 / 2 + η') * Real.log y =
        (-(1 / 2 : ℝ)) + (-((1 / 2 + η') * Real.log y - η')) by dsimp only [y]; ring,
      Real.rpow_add hlogx0, Real.rpow_neg hlogx0.le, ← Real.sqrt_eq_rpow]
  calc (F.card : ℝ)
      ≤ C * x * (Real.log x) ^ ((y - 2) / 2) /
          ((Real.log x) ^ ((1 / 2 + η') * Real.log y) * y ^ t) := hdiv
    _ = C * (x / Real.sqrt (Real.log x)) *
          (Real.log x) ^ (-((1 / 2 + η') * Real.log y - η')) * y ^ (-t) := by
        rw [div_mul_eq_div_div, mul_div_assoc, hlog_pow, Real.rpow_neg hy0.le]; ring

/-- Simplified Chernoff upper-tail bound for `Nat.omegaOne` on sums of two squares: for every
`η' > 0`, there exists `C > 0` such that for all `x ≥ 3` and `t : ℝ`,
`#{n ∈ S₂ ∩ [1, x] | (1/2 + η') log log x + t ≤ omegaOne n} ≤ C (x / √(log x)) (1 + 2 η')^(-t)`.
-/
theorem exists_card_omegaOne_ge_le {η' : ℝ} (hη' : 0 < η') :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ t : ℝ,
      (((Icc 1 ⌊x⌋₊).filter fun n ↦
          IsSumTwoSq n ∧
            (1 / 2 + η') * Real.log (Real.log x) + t ≤ (omegaOne n : ℝ)).card : ℝ) ≤
        C * (x / Real.sqrt (Real.log x)) * (1 + 2 * η') ^ (-t) := by
  obtain ⟨C, hCpos, hC⟩ := exists_card_omegaOne_ge_le_rpow hη'
  refine ⟨C, hCpos, fun x hx t ↦ ?_⟩
  have hδ : 0 < (1 / 2 + η') * Real.log (1 + 2 * η') - η' := by
    convert chernoff_exponent_pos (u := 2 * η') (by linarith) (by linarith) using 1; ring
  have hrpow_le : (Real.log x) ^ (-((1 / 2 + η') * Real.log (1 + 2 * η') - η')) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_lt_log_of_three_le hx).le (by linarith)
  have h1 : 0 ≤ C * (x / Real.sqrt (Real.log x)) := by
    have hx0 : 0 ≤ x := by linarith
    positivity
  have h2 : 0 ≤ (1 + 2 * η') ^ (-t) := (Real.rpow_pos_of_pos (by linarith) _).le
  calc (((Icc 1 ⌊x⌋₊).filter fun n ↦
          IsSumTwoSq n ∧
            (1 / 2 + η') * Real.log (Real.log x) + t ≤ (omegaOne n : ℝ)).card : ℝ)
      ≤ C * (x / Real.sqrt (Real.log x)) *
          (Real.log x) ^ (-((1 / 2 + η') * Real.log (1 + 2 * η') - η')) *
          (1 + 2 * η') ^ (-t) := hC x hx t
    _ ≤ C * (x / Real.sqrt (Real.log x)) * 1 * (1 + 2 * η') ^ (-t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le h1) h2
    _ = C * (x / Real.sqrt (Real.log x)) * (1 + 2 * η') ^ (-t) := by ring

/-- Exact Chernoff lower-tail bound for `Nat.omegaOne` on sums of two squares, valid for every
`0 < η' < 1 / 2`. -/
theorem exists_card_omegaOne_le_le_rpow {η' : ℝ} (hη'0 : 0 < η') (hη'1 : η' < 1 / 2) :
    ∃ C > 0, ∀ x : ℝ, 3 ≤ x → ∀ t : ℝ,
      (((Icc 1 ⌊x⌋₊).filter fun n ↦
          IsSumTwoSq n ∧
            (omegaOne n : ℝ) ≤ (1 / 2 - η') * Real.log (Real.log x) - t).card : ℝ) ≤
        C * (x / Real.sqrt (Real.log x)) *
          (Real.log x) ^ (-((1 / 2 - η') * Real.log (1 - 2 * η') + η')) *
          (1 - 2 * η') ^ t := by
  let y : ℝ := 1 - 2 * η'
  have hy0 : 0 < y := by dsimp only [y]; linarith
  have hy1 : y ≤ 1 := by dsimp only [y]; linarith
  obtain ⟨C, hCpos, hC⟩ := exists_sum_rpow_omegaOne_le hy0
  refine ⟨C, hCpos, fun x hx t ↦ ?_⟩
  have hlogx0 : 0 < Real.log x := by linarith [one_lt_log_of_three_le hx]
  let F := (Icc 1 ⌊x⌋₊).filter fun n ↦
    IsSumTwoSq n ∧ (omegaOne n : ℝ) ≤ (1 / 2 - η') * Real.log (Real.log x) - t
  have hmarkov : (F.card : ℝ) * y ^ ((1 / 2 - η') * Real.log (Real.log x) - t) ≤
      C * x * (Real.log x) ^ ((y - 2) / 2) :=
    calc (F.card : ℝ) * y ^ ((1 / 2 - η') * Real.log (Real.log x) - t)
        = ∑ _n ∈ F, y ^ ((1 / 2 - η') * Real.log (Real.log x) - t) := by simp
      _ ≤ ∑ n ∈ F, y ^ omegaOne n := sum_le_sum fun n hn ↦ by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hy0 hy1 (mem_filter.mp hn).2.2
      _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, y ^ omegaOne n :=
          sum_le_sum_of_subset_of_nonneg (fun n hn ↦
            mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
            fun _ _ _ ↦ pow_nonneg hy0.le _
      _ ≤ C * x * (Real.log x) ^ ((y - 2) / 2) := hC x (by linarith)
  have hden : y ^ ((1 / 2 - η') * Real.log (Real.log x) - t) =
      (Real.log x) ^ ((1 / 2 - η') * Real.log y) * y ^ (-t) := by
    rw [sub_eq_add_neg, Real.rpow_add hy0, Real.rpow_def_of_pos hy0, Real.rpow_def_of_pos hlogx0]
    congr 2; ring
  have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos hy0 _)).mpr hmarkov
  rw [hden] at hdiv
  have hlog_pow : (Real.log x) ^ ((y - 2) / 2) / (Real.log x) ^ ((1 / 2 - η') * Real.log y) =
      (Real.sqrt (Real.log x))⁻¹ * (Real.log x) ^ (-((1 / 2 - η') * Real.log y + η')) := by
    rw [← Real.rpow_sub hlogx0,
      show (y - 2) / 2 - (1 / 2 - η') * Real.log y =
        (-(1 / 2 : ℝ)) + (-((1 / 2 - η') * Real.log y + η')) by dsimp only [y]; ring,
      Real.rpow_add hlogx0, Real.rpow_neg hlogx0.le, ← Real.sqrt_eq_rpow]
  calc (F.card : ℝ)
      ≤ C * x * (Real.log x) ^ ((y - 2) / 2) /
          ((Real.log x) ^ ((1 / 2 - η') * Real.log y) * y ^ (-t)) := hdiv
    _ = C * (x / Real.sqrt (Real.log x)) *
          (Real.log x) ^ (-((1 / 2 - η') * Real.log y + η')) * y ^ t := by
        rw [div_mul_eq_div_div, mul_div_assoc, hlog_pow, Real.rpow_neg hy0.le, div_inv_eq_mul]
        ring

/-! ### Section 5: Normal Order of `omegaOne` and `log (r2 n)` on `sumTwoSqSet` -/

private lemma tendsto_sqrt_log_div_sqrt :
    Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x) / Real.sqrt x) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun x ↦ by simp
  have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x / x)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h0
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.sqrt_div (Real.log_nonneg hx)]

private lemma sqrt_eq_sqrt_log_div_sqrt_mul {x : ℝ} (hx : 2 ≤ x) :
    Real.sqrt x = (Real.sqrt (Real.log x) / Real.sqrt x) * (x / Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  field_simp [(Real.sqrt_pos.mpr hx0).ne', (Real.sqrt_pos.mpr hlogx).ne']
  nlinarith [hsq]

private lemma hasZeroDensityIn_of_inter_subset {B C A : Set ℕ}
    (hsub : B ∩ A ⊆ C) (hC : HasZeroDensityIn C A) : HasZeroDensityIn B A := by
  classical
  have heq : HasZeroDensityIn (B ∩ A) A ↔ HasZeroDensityIn B A := by
    rw [hasZeroDensityIn_iff_filter, hasZeroDensityIn_iff_filter]
    refine tendsto_congr fun x ↦ ?_
    congr 2
    exact congrArg Finset.card (filter_congr fun n _ ↦ by simp [Set.mem_inter_iff])
  exact heq.mp (hasZeroDensityIn_mono hsub hC)

/-- Normal order concentration of `Nat.omegaOne` on `Nat.sumTwoSqSet`: for every `ε > 0`,
the set `{n | ε * log (log n) < |omegaOne n - (1 / 2) * log (log n)|}` has zero relative
density in `Nat.sumTwoSqSet`. -/
theorem hasZeroDensityIn_omegaOne_sub_half_log_log {ε : ℝ} (hε : 0 < ε) :
    HasZeroDensityIn
      {n : ℕ | ε * Real.log (Real.log (n : ℝ)) <
        |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))|}
      sumTwoSqSet := by
  classical
  set B : Set ℕ := {n : ℕ | ε * Real.log (Real.log (n : ℝ)) <
    |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))|}
  apply hasZeroDensityIn_sumTwoSqSet_of_tendsto_div_landau
  let η : ℝ := min (ε / 2) (1 / 5)
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_eps : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) (1 / 5 : ℝ)]
  have hη_le_fifth : η ≤ 1 / 5 := min_le_right _ _
  obtain ⟨C₁, _, hC₁⟩ := exists_card_omegaOne_ge_le_rpow hη0
  obtain ⟨C₂, _, hC₂⟩ := exists_card_omegaOne_le_le_rpow hη0 (by linarith)
  let δ₁ : ℝ := (1 / 2 + η) * Real.log (1 + 2 * η) - η
  let δ₂ : ℝ := (1 / 2 - η) * Real.log (1 - 2 * η) + η
  have hδ₁ : 0 < δ₁ := by
    convert chernoff_exponent_pos (u := 2 * η) (by linarith) (by linarith) using 1
    dsimp only [δ₁]; ring
  have hδ₂ : 0 < δ₂ := by
    convert chernoff_exponent_pos (u := -(2 * η)) (by linarith) (by linarith) using 1
    dsimp only [δ₂]; rw [show (1 : ℝ) + -(2 * η) = 1 - 2 * η by ring]; ring
  let ub : ℝ → ℝ := fun x ↦
    Real.sqrt (Real.log x) / Real.sqrt x +
      C₁ * (Real.log x) ^ (-δ₁) + C₂ * (Real.log x) ^ (-δ₂)
  have hub_tendsto : Tendsto ub atTop (nhds 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ C₁ * (Real.log x) ^ (-δ₁)) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hδ₁).comp Real.tendsto_log_atTop).const_mul C₁
    have ht2 : Tendsto (fun x : ℝ ↦ C₂ * (Real.log x) ^ (-δ₂)) atTop (nhds 0) := by
      simpa [mul_zero] using
        ((tendsto_rpow_neg_atTop hδ₂).comp Real.tendsto_log_atTop).const_mul C₂
    simpa [ub] using (tendsto_sqrt_log_div_sqrt.add ht1).add ht2
  refine squeeze_zero' ?_ ?_ hub_tendsto
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have : 0 ≤ x := by linarith
    positivity
  · let X₀ : ℝ := max 9 (Real.exp (Real.exp (((1 / 2 + 2 * η) * Real.log 2) / η + 2)))
    filter_upwards [eventually_ge_atTop X₀] with x hx
    have hx9 : 9 ≤ x := le_trans (le_max_left _ _) hx
    have hx3 : 3 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hlogx0 : 0 < Real.log x := by linarith [one_lt_log_of_three_le hx3]
    have hL_ge : ((1 / 2 + 2 * η) * Real.log 2) / η + 2 ≤ Real.log (Real.log x) := by
      have h2 : Real.exp (((1 / 2 + 2 * η) * Real.log 2) / η + 2) ≤ Real.log x := by
        rw [← Real.log_exp (Real.exp _)]
        exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hx)
      rw [← Real.log_exp (((1 / 2 + 2 * η) * Real.log 2) / η + 2)]
      exact Real.log_le_log (Real.exp_pos _) h2
    let F_small := Icc 1 ⌊Real.sqrt x⌋₊
    let F_hi := (Icc 1 ⌊x⌋₊).filter fun n ↦
      IsSumTwoSq n ∧ (1 / 2 + η) * Real.log (Real.log x) + 0 ≤ (omegaOne n : ℝ)
    let F_lo := (Icc 1 ⌊x⌋₊).filter fun n ↦
      IsSumTwoSq n ∧ (omegaOne n : ℝ) ≤ (1 / 2 - η) * Real.log (Real.log x) - 0
    have hsub : (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n) ⊆
        F_small ∪ (F_hi ∪ F_lo) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnB, hnS⟩
      rcases mem_Icc.mp hnI with ⟨hn1, hnx⟩
      by_cases hle : (n : ℝ) ≤ Real.sqrt x
      · exact mem_union_left _ (mem_Icc.mpr ⟨hn1, Nat.le_floor hle⟩)
      · push Not at hle
        have hsqrt3 : 3 ≤ Real.sqrt x := by
          rw [show (3 : ℝ) = Real.sqrt 9 by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hx9
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by linarith
        have hlogn1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn3
        have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
        have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
          Real.log_le_log (by linarith) ((Nat.le_floor_iff hx0.le).mp hnx)
        have hlogn_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (n : ℝ) := by
          have h1 := Real.log_le_log (by linarith : 0 < Real.sqrt x) hle.le
          rw [Real.log_sqrt hx0.le] at h1; linarith
        have hLn_le : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log x) :=
          Real.log_le_log hlogn_pos hlogn_le
        have hLn_ge : Real.log (Real.log x) - Real.log 2 ≤ Real.log (Real.log (n : ℝ)) := by
          have h1 := Real.log_le_log (by positivity) hlogn_ge
          rw [Real.log_mul (by norm_num) hlogx0.ne', one_div, Real.log_inv] at h1; linarith
        have hLn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn1
        have hB2 : (2 * η) * Real.log (Real.log (n : ℝ)) <
            |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))| := by
          have : ε * Real.log (Real.log (n : ℝ)) <
              |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))| := hnB
          nlinarith
        rcases lt_abs.mp hB2 with hhi | hlo
        · refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hnI, hnS, ?_⟩))
          have h1 := mul_le_mul_of_nonneg_left hLn_ge (show (0 : ℝ) ≤ 1 / 2 + 2 * η by linarith)
          have h2 := (div_le_iff₀ hη0).mp (show ((1 / 2 + 2 * η) * Real.log 2) / η ≤
            Real.log (Real.log x) by linarith)
          linarith
        · refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hnI, hnS, ?_⟩))
          have h1 := mul_le_mul_of_nonneg_left hLn_le (show (0 : ℝ) ≤ 1 / 2 - 2 * η by linarith)
          nlinarith
    have hcard_le : (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ) ≤
        (F_small.card : ℝ) + (F_hi.card : ℝ) + (F_lo.card : ℝ) := by
      exact_mod_cast le_trans (card_le_card hsub)
        (le_trans (card_union_le _ _) (by linarith [card_union_le F_hi F_lo]))
    have hsmall : (F_small.card : ℝ) ≤ Real.sqrt x := by
      rw [show F_small.card = ⌊Real.sqrt x⌋₊ by simp [F_small]]
      exact Nat.floor_le (Real.sqrt_nonneg x)
    have hhi_le : (F_hi.card : ℝ) ≤
        C₁ * (x / Real.sqrt (Real.log x)) * (Real.log x) ^ (-δ₁) := by
      simpa [F_hi, δ₁] using hC₁ x hx3 0
    have hlo_le : (F_lo.card : ℝ) ≤
        C₂ * (x / Real.sqrt (Real.log x)) * (Real.log x) ^ (-δ₂) := by
      simpa [F_lo, δ₂] using hC₂ x hx3 0
    rw [div_le_iff₀ (_root_.div_pos hx0 (Real.sqrt_pos.mpr hlogx0))]
    calc (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ)
        ≤ (F_small.card : ℝ) + (F_hi.card : ℝ) + (F_lo.card : ℝ) := hcard_le
      _ ≤ Real.sqrt x + C₁ * (x / Real.sqrt (Real.log x)) * (Real.log x) ^ (-δ₁) +
            C₂ * (x / Real.sqrt (Real.log x)) * (Real.log x) ^ (-δ₂) := by
          linarith [hsmall, hhi_le, hlo_le]
      _ = ub x * (x / Real.sqrt (Real.log x)) := by
          dsimp only [ub]
          rw [add_mul, add_mul, ← sqrt_eq_sqrt_log_div_sqrt_mul (by linarith : 2 ≤ x)]
          ring

/-- Relative zero-density upper bound for `Nat.r2Factor` on `Nat.sumTwoSqSet`: for every `ε > 0`,
the set `{n | (log n) ^ ε ≤ r2Factor n}` has zero relative density in `Nat.sumTwoSqSet`. -/
theorem hasZeroDensityIn_r2Factor_ge {ε : ℝ} (hε : 0 < ε) :
    HasZeroDensityIn {n : ℕ | (Real.log (n : ℝ)) ^ ε ≤ r2Factor n} sumTwoSqSet := by
  classical
  set B : Set ℕ := {n : ℕ | (Real.log (n : ℝ)) ^ ε ≤ r2Factor n}
  apply hasZeroDensityIn_sumTwoSqSet_of_tendsto_div_landau
  obtain ⟨C, _, hC⟩ := exists_sum_r2Factor_le
  let ub : ℝ → ℝ := fun x ↦
    Real.sqrt (Real.log x) / Real.sqrt x + C * ((1 / 2 : ℝ) * Real.log x) ^ (-ε)
  have hub_tendsto : Tendsto ub atTop (nhds 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) Real.tendsto_log_atTop
    have ht2 : Tendsto (fun x : ℝ ↦ C * ((1 / 2 : ℝ) * Real.log x) ^ (-ε)) atTop (nhds 0) := by
      simpa [mul_zero] using ((tendsto_rpow_neg_atTop hε).comp ht1).const_mul C
    simpa [ub] using tendsto_sqrt_log_div_sqrt.add ht2
  refine squeeze_zero' ?_ ?_ hub_tendsto
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    have : 0 ≤ x := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (9 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
    let F_small := Icc 1 ⌊Real.sqrt x⌋₊
    let F_big := (Icc 1 ⌊x⌋₊).filter fun n ↦
      IsSumTwoSq n ∧ ((1 / 2 : ℝ) * Real.log x) ^ ε ≤ r2Factor n
    have hsub : (Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n) ⊆ F_small ∪ F_big := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnI, hnB, hnS⟩
      rcases mem_Icc.mp hnI with ⟨hn1, _⟩
      by_cases hle : (n : ℝ) ≤ Real.sqrt x
      · exact mem_union_left _ (mem_Icc.mpr ⟨hn1, Nat.le_floor hle⟩)
      · push Not at hle
        refine mem_union_right _ (mem_filter.mpr ⟨hnI, hnS, ?_⟩)
        have hlogn_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (n : ℝ) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hx0) hle.le
          rw [Real.log_sqrt hx0.le] at h1; linarith
        exact le_trans (Real.rpow_le_rpow (by positivity) hlogn_ge hε.le) hnB
    have hcard_le : (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ) ≤
        (F_small.card : ℝ) + (F_big.card : ℝ) := by
      exact_mod_cast le_trans (card_le_card hsub) (card_union_le _ _)
    have hsmall : (F_small.card : ℝ) ≤ Real.sqrt x := by
      rw [show F_small.card = ⌊Real.sqrt x⌋₊ by simp [F_small]]
      exact Nat.floor_le (Real.sqrt_nonneg x)
    have hbig_le : (F_big.card : ℝ) ≤
        C * ((1 / 2 : ℝ) * Real.log x) ^ (-ε) * (x / Real.sqrt (Real.log x)) := by
      have hmarkov : (F_big.card : ℝ) * ((1 / 2 : ℝ) * Real.log x) ^ ε ≤
          C * x / Real.sqrt (Real.log x) :=
        calc (F_big.card : ℝ) * ((1 / 2 : ℝ) * Real.log x) ^ ε
            = ∑ _n ∈ F_big, ((1 / 2 : ℝ) * Real.log x) ^ ε := by simp
          _ ≤ ∑ n ∈ F_big, r2Factor n := sum_le_sum fun n hn ↦ (mem_filter.mp hn).2.2
          _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter IsSumTwoSq, r2Factor n :=
              sum_le_sum_of_subset_of_nonneg (fun n hn ↦
                mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩)
                fun n _ _ ↦ r2Factor_nonneg n
          _ ≤ C * x / Real.sqrt (Real.log x) := hC x (by linarith)
      have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) ε)).mpr hmarkov
      calc (F_big.card : ℝ)
          ≤ (C * x / Real.sqrt (Real.log x)) / ((1 / 2 : ℝ) * Real.log x) ^ ε := hdiv
        _ = C * ((1 / 2 : ℝ) * Real.log x) ^ (-ε) * (x / Real.sqrt (Real.log x)) := by
            rw [Real.rpow_neg (by positivity)]; ring
    rw [div_le_iff₀ (_root_.div_pos hx0 (Real.sqrt_pos.mpr hlogx))]
    calc (((Icc 1 ⌊x⌋₊).filter (fun n ↦ n ∈ B ∧ IsSumTwoSq n)).card : ℝ)
        ≤ (F_small.card : ℝ) + (F_big.card : ℝ) := hcard_le
      _ ≤ Real.sqrt x + C * ((1 / 2 : ℝ) * Real.log x) ^ (-ε) * (x / Real.sqrt (Real.log x)) := by
          linarith [hsmall, hbig_le]
      _ = ub x * (x / Real.sqrt (Real.log x)) := by
          dsimp only [ub]
          rw [add_mul, ← sqrt_eq_sqrt_log_div_sqrt_mul (by linarith : 2 ≤ x)]

/-- Normal order concentration of `Real.log (Nat.r2 n)` on `Nat.sumTwoSqSet`: for every `ε > 0`,
the set `{n | ε * log (log n) < |log (r2 n) - ((1 / 2) * log 2) * log (log n)|}` has zero
relative density in `Nat.sumTwoSqSet`. -/
theorem hasZeroDensityIn_log_r2_sub_normal_order {ε : ℝ} (hε : 0 < ε) :
    HasZeroDensityIn
      {n : ℕ | ε * Real.log (Real.log (n : ℝ)) <
        |Real.log (r2 n : ℝ) - ((1 / 2) * Real.log 2) * Real.log (Real.log (n : ℝ))|}
      sumTwoSqSet := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let M : ℝ := Real.exp (Real.exp (3 * Real.log 4 / ε + 2))
  let E₀ : Set ℕ := {n : ℕ | (n : ℝ) ≤ M}
  let E₁ : Set ℕ := {n : ℕ | (ε / (3 * Real.log 2)) * Real.log (Real.log (n : ℝ)) <
    |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))|}
  let E₂ : Set ℕ := {n : ℕ | (Real.log (n : ℝ)) ^ (ε / 3) ≤ r2Factor n}
  have hE₀ : HasZeroDensityIn E₀ sumTwoSqSet :=
    hasZeroDensityIn_of_finite infinite_sumTwoSqSet
      ((Set.finite_le_nat ⌊M⌋₊).subset fun n hn ↦ Nat.le_floor hn)
  have hU : HasZeroDensityIn ((E₀ ∪ E₁) ∪ E₂) sumTwoSqSet :=
    hasZeroDensityIn_union (hasZeroDensityIn_union hE₀
      (hasZeroDensityIn_omegaOne_sub_half_log_log (by positivity)))
      (hasZeroDensityIn_r2Factor_ge (by positivity))
  refine hasZeroDensityIn_of_inter_subset (fun n ⟨hnB, hnS⟩ ↦ ?_) hU
  by_contra hnot
  have hnot0 : n ∉ E₀ := fun h ↦ hnot (Or.inl (Or.inl h))
  have hnot1 : n ∉ E₁ := fun h ↦ hnot (Or.inl (Or.inr h))
  have hnot2 : n ∉ E₂ := fun h ↦ hnot (Or.inr h)
  have hn_gt_M : M < (n : ℝ) := lt_of_not_ge hnot0
  have hlogn_gt : Real.exp (3 * Real.log 4 / ε + 2) < Real.log (n : ℝ) := by
    rw [← Real.log_exp (Real.exp _)]
    exact Real.log_lt_log (Real.exp_pos _) hn_gt_M
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans (Real.exp_pos _) hlogn_gt
  have hLn_gt : 3 * Real.log 4 / ε + 2 < Real.log (Real.log (n : ℝ)) := by
    rw [← Real.log_exp (3 * Real.log 4 / ε + 2)]
    exact Real.log_lt_log (Real.exp_pos _) hlogn_gt
  have hn0 : n ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn_gt_M; linarith [Real.exp_pos (Real.exp (3 * Real.log 4 / ε + 2))]
  have hr2f_ge1 : 1 ≤ r2Factor n := one_le_r2Factor_of_isSumTwoSq hn0 (mem_sumTwoSqSet.mp hnS)
  have hr2f_pos : 0 < r2Factor n := by linarith
  have hlog_r2 : Real.log (r2 n : ℝ) =
      Real.log 4 + (omegaOne n : ℝ) * Real.log 2 + Real.log (r2Factor n) := by
    rw [r2_eq_four_mul_two_pow_omegaOne_mul_r2Factor n,
      Real.log_mul (by positivity) hr2f_pos.ne',
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hb1 : |Real.log 4| < (ε / 3) * Real.log (Real.log (n : ℝ)) := by
    rw [abs_of_pos hlog4]
    linarith [(div_lt_iff₀ hε).mp
      (show 3 * Real.log 4 / ε < Real.log (Real.log (n : ℝ)) by linarith)]
  have hb2 : |((omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))) * Real.log 2| ≤
      (ε / 3) * Real.log (Real.log (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hlog2]
    calc |(omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))| * Real.log 2
        ≤ ((ε / (3 * Real.log 2)) * Real.log (Real.log (n : ℝ))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (not_lt.mp hnot1) hlog2.le
      _ = (ε / 3) * Real.log (Real.log (n : ℝ)) := by field_simp [hlog2.ne']
  have hb3 : |Real.log (r2Factor n)| ≤ (ε / 3) * Real.log (Real.log (n : ℝ)) := by
    rw [abs_of_nonneg (Real.log_nonneg hr2f_ge1)]
    calc Real.log (r2Factor n) ≤ Real.log ((Real.log (n : ℝ)) ^ (ε / 3)) :=
          Real.log_le_log hr2f_pos (not_le.mp hnot2).le
      _ = (ε / 3) * Real.log (Real.log (n : ℝ)) := Real.log_rpow hlogn_pos _
  have hrew : Real.log (r2 n : ℝ) - ((1 / 2) * Real.log 2) * Real.log (Real.log (n : ℝ)) =
      (Real.log 4 + ((omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))) * Real.log 2) +
        Real.log (r2Factor n) := by rw [hlog_r2]; ring
  have htri : |Real.log (r2 n : ℝ) - ((1 / 2) * Real.log 2) * Real.log (Real.log (n : ℝ))| <
      ε * Real.log (Real.log (n : ℝ)) := by
    rw [hrew]
    have h1 := abs_add_le
      (Real.log 4 + ((omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))) * Real.log 2)
      (Real.log (r2Factor n))
    have h2 := abs_add_le (Real.log 4)
      (((omegaOne n : ℝ) - (1 / 2) * Real.log (Real.log (n : ℝ))) * Real.log 2)
    linarith
  exact not_lt_of_gt htri hnB

private lemma exists_hasFullDensityIn_div_log_log_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hf : ∀ ε : ℝ, 0 < ε →
      HasZeroDensityIn
        {n : ℕ | ε * Real.log (Real.log (n : ℝ)) < |f n - L * Real.log (Real.log (n : ℝ))|}
        sumTwoSqSet) :
    ∃ S : Set ℕ, HasFullDensityIn S sumTwoSqSet ∧
      Tendsto (fun n : ℕ ↦ f n / Real.log (Real.log (n : ℝ)))
        (atTop ⊓ Filter.principal S) (nhds L) := by
  let E : ℕ → Set ℕ := fun k ↦
    {n : ℕ | ((1 : ℝ) / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ)) <
      |f n - L * Real.log (Real.log (n : ℝ))|}
  let S_seq : ℕ → Set ℕ := fun k ↦ sumTwoSqSet \ E k
  have hS_full : ∀ k : ℕ, HasFullDensityIn (S_seq k) sumTwoSqSet := fun k ↦ by
    rw [hasFullDensityIn_def]
    refine ⟨Set.sdiff_subset, hasZeroDensityIn_mono (fun n hn ↦ ?_)
      (hf _ (_root_.div_pos zero_lt_one (show (0 : ℝ) < (k : ℝ) + 1 by positivity)))⟩
    by_contra hnot
    exact hn.2 ⟨hn.1, hnot⟩
  obtain ⟨S, hS_full_all, hS_fin⟩ := exists_hasFullDensityIn_of_countable hS_full
  refine ⟨S, hS_full_all, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := (hS_fin k).bddAbove
  rw [Filter.eventually_inf_principal]
  filter_upwards [eventually_ge_atTop (max (N₀ + 1) 3)] with n hn hnS
  have hnN₀ : N₀ < n := lt_of_lt_of_le (Nat.lt_succ_self N₀) (le_trans (le_max_left _ _) hn)
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hLn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (one_lt_log_of_three_le hn3)
  have hnSk : n ∈ S_seq k := by
    by_contra hnot
    have := hN₀ ⟨hnS, hnot⟩
    omega
  have hbound : |f n - L * Real.log (Real.log (n : ℝ))| ≤
      ((1 : ℝ) / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ)) := not_lt.mp hnSk.2
  rw [Real.dist_eq,
    show f n / Real.log (Real.log (n : ℝ)) - L =
      (f n - L * Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) by
      field_simp [hLn_pos.ne'],
    abs_div, abs_of_pos hLn_pos]
  calc |f n - L * Real.log (Real.log (n : ℝ))| / Real.log (Real.log (n : ℝ))
      ≤ (((1 : ℝ) / ((k : ℝ) + 1)) * Real.log (Real.log (n : ℝ))) /
          Real.log (Real.log (n : ℝ)) := div_le_div_of_nonneg_right hbound hLn_pos.le
    _ = 1 / ((k : ℝ) + 1) := by field_simp [hLn_pos.ne']
    _ < ε := hk

/-- Diagonalized normal order of `Nat.omegaOne` on `Nat.sumTwoSqSet`: there exists a subset
`S ⊆ Nat.sumTwoSqSet` of full relative density such that
`omegaOne n / log (log n) → 1 / 2` along `S`. -/
theorem exists_hasFullDensityIn_omegaOne_tendsto :
    ∃ S : Set ℕ, HasFullDensityIn S sumTwoSqSet ∧
      Tendsto (fun n : ℕ ↦ (omegaOne n : ℝ) / Real.log (Real.log (n : ℝ)))
        (atTop ⊓ Filter.principal S) (nhds (1 / 2)) :=
  exists_hasFullDensityIn_div_log_log_tendsto fun _ hε ↦
    hasZeroDensityIn_omegaOne_sub_half_log_log hε

/-- Diagonalized normal order of `Real.log (Nat.r2 n)` on `Nat.sumTwoSqSet`: there exists a subset
`S ⊆ Nat.sumTwoSqSet` of full relative density such that
`log (r2 n) / log (log n) → (1 / 2) * log 2` along `S`. -/
theorem exists_hasFullDensityIn_log_r2_tendsto :
    ∃ S : Set ℕ, HasFullDensityIn S sumTwoSqSet ∧
      Tendsto (fun n : ℕ ↦ Real.log (r2 n : ℝ) / Real.log (Real.log (n : ℝ)))
        (atTop ⊓ Filter.principal S) (nhds ((1 / 2) * Real.log 2)) :=
  exists_hasFullDensityIn_div_log_log_tendsto fun _ hε ↦
    hasZeroDensityIn_log_r2_sub_normal_order hε

end Nat
