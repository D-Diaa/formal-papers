module

public import PaperLib.NumberTheory.ArithmeticFunction.ComplexTotient
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Coprime Möbius Logarithmic Sums: Recurrences and Non-Negativity

This module develops the coprime-restricted Möbius logarithmic sum
$$\check{m}_q^{(k)}(X, \sigma) =
  \sum_{\substack{1 \le n \le \lfloor X \rfloor_+ \\ \gcd(n, q) = 1}}
    \frac{\mu(n)}{n^\sigma} \log^k\left(\frac{X}{n}\right)$$
(`ArithmeticFunction.checkMoebiusSum`) under standard Lean axioms, establishing its prime-factor
modulus recurrence, logarithmic integral recurrences, modulus-extension inequality, and global
non-negativity $0 \le \check{m}_q^{(k)}(X, \sigma)$ for all $q \ge 1$, $k \ge 1$, $X \in
\mathbb{R}$, and $\sigma \ge 1$.

## Main declarations

- `ArithmeticFunction.checkMoebiusSum`: coprime-restricted Möbius logarithmic sum, with API
  lemmas `checkMoebiusSum_def`, `checkMoebiusSum_apply`, `checkMoebiusSum_eq_zero_of_lt_one`,
  `checkMoebiusSum_one_of_pos`, `checkMoebiusSum_zero_one`,
  `checkMoebiusSum_one_of_one_le_lt_two`, `checkMoebiusSum_eq_sum_posLog`, and
  `checkMoebiusSum_congr_coprime`.
- `ArithmeticFunction.checkMoebiusSum_mul_prime_of_not_dvd` and
  `ArithmeticFunction.checkMoebiusSum_le_totient_mul_of_one`: prime-factor recurrence and modulus
  extension multiplying an unweighted $(q = 1)$ bound by $q / \varphi(q)$.
- `ArithmeticFunction.continuousOn_checkMoebiusSum_exp`,
  `ArithmeticFunction.checkMoebiusSum_succ_eq_integral`,
  `ArithmeticFunction.checkMoebiusSum_one_add_eq`, and
  `ArithmeticFunction.checkMoebiusSum_two_one_add_eq`: continuity in $\log X$ and integral
  identities shifting $k \mapsto k + 1$ and $\sigma = 1 \mapsto 1 + \varepsilon$.
- `ArithmeticFunction.checkMoebiusSum_nonneg`: non-negativity $0 \le \check{m}_q^{(k)}(X, \sigma)$
  for all $q \ge 1$, $k \ge 1$, $X \in \mathbb{R}$, and $\sigma \ge 1$.
- `ArithmeticFunction.checkMoebiusSum_three_one_five_halves`: explicit finite evaluation.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators Interval Topology

namespace ArithmeticFunction

/-! ### 1. Definition and elementary properties -/

/-- Coprime-restricted Möbius logarithmic sum
$$\check{m}_q^{(k)}(X, \sigma) =
  \sum_{\substack{1 \le n \le \lfloor X \rfloor_+ \\ \gcd(n, q) = 1}}
    \frac{\mu(n)}{n^\sigma} \log^k\left(\frac{X}{n}\right).$$ -/
noncomputable def checkMoebiusSum (q k : ℕ) (X σ : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · q),
    (μ n : ℝ) / (n : ℝ) ^ σ * Real.log (X / (n : ℝ)) ^ k

/-- Definitional unfolding of `ArithmeticFunction.checkMoebiusSum`. -/
theorem checkMoebiusSum_def (q k : ℕ) (X σ : ℝ) :
    checkMoebiusSum q k X σ =
      ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · q),
        (μ n : ℝ) / (n : ℝ) ^ σ * Real.log (X / (n : ℝ)) ^ k := by
  rfl

/-- Pointwise evaluation of `ArithmeticFunction.checkMoebiusSum`. -/
@[grind =]
theorem checkMoebiusSum_apply (q k : ℕ) (X σ : ℝ) :
    checkMoebiusSum q k X σ =
      ∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · q),
        (μ n : ℝ) / (n : ℝ) ^ σ * Real.log (X / (n : ℝ)) ^ k := by
  rfl

/-- When $X < 1$, `⌊X⌋₊ = 0`, so `checkMoebiusSum q k X σ = 0`. -/
theorem checkMoebiusSum_eq_zero_of_lt_one (q k : ℕ) {X : ℝ} (hX : X < 1) (σ : ℝ) :
    checkMoebiusSum q k X σ = 0 := by
  rw [checkMoebiusSum_apply, Nat.floor_eq_zero.mpr hX]
  simp

/-- At $X = 1$ and $k \ge 1$, `checkMoebiusSum q k 1 σ = 0` since $\log(1 / 1) = 0$. -/
@[simp]
theorem checkMoebiusSum_one_of_pos (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (σ : ℝ) :
    checkMoebiusSum q k 1 σ = 0 := by
  have hk0 : k ≠ 0 := by omega
  rw [checkMoebiusSum_apply, Nat.floor_one]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn1 : n = 1 := by
    have hmem := (Finset.mem_filter.mp hn).1
    rw [Finset.mem_Icc] at hmem
    omega
  subst hn1
  simp [zero_pow hk0]

private lemma filter_Icc_one_one_coprime (q : ℕ) :
    (Finset.Icc 1 1).filter (Nat.Coprime · q) = {1} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    omega
  · rintro rfl
    exact ⟨⟨le_rfl, le_rfl⟩, Nat.coprime_one_left q⟩

/-- At $k = 0$ and $X = 1$, `checkMoebiusSum q 0 1 σ = 1` for every $q \in \mathbb{N}$ since
$\gcd(1, q) = 1$ and $(\log 1)^0 = 1$. -/
@[simp]
theorem checkMoebiusSum_zero_one (q : ℕ) (σ : ℝ) :
    checkMoebiusSum q 0 1 σ = 1 := by
  rw [checkMoebiusSum_apply, Nat.floor_one, filter_Icc_one_one_coprime]
  simp

/-- On $1 \le X < 2$, only the $n = 1$ summand contributes, yielding $(\log X)^k$. -/
theorem checkMoebiusSum_one_of_one_le_lt_two (q k : ℕ) {X : ℝ} (hX1 : 1 ≤ X) (hX2 : X < 2)
    (σ : ℝ) :
    checkMoebiusSum q k X σ = Real.log X ^ k := by
  have hfl : ⌊X⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by
    norm_num; linarith⟩
  rw [checkMoebiusSum_apply, hfl, filter_Icc_one_one_coprime]
  simp

/-- For $k \ge 1$, $X > 0$, and $N \ge \lfloor X \rfloor_+$, replacing $\log(X / n)$ by
$\log^+(X / n)$ extends the summation range cleanly to $[1, N]$. -/
theorem checkMoebiusSum_eq_sum_posLog (q : ℕ) {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X)
    {N : ℕ} (hN : ⌊X⌋₊ ≤ N) (σ : ℝ) :
    checkMoebiusSum q k X σ =
      ∑ n ∈ (Finset.Icc 1 N).filter (Nat.Coprime · q),
        (μ n : ℝ) / (n : ℝ) ^ σ * Real.posLog (X / (n : ℝ)) ^ k := by
  have hk0 : k ≠ 0 := by omega
  rw [checkMoebiusSum_apply]
  have hsub : (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · q) ⊆
      (Finset.Icc 1 N).filter (Nat.Coprime · q) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hN⟩, hn.2⟩
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
    have hn_fl : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hn.1.2
    have hn_le : (n : ℝ) ≤ X := hn_fl.trans (Nat.floor_le hX.le)
    have hdiv : 1 ≤ |X / (n : ℝ)| := by
      rw [abs_of_pos (div_pos hX hn_pos)]
      exact (one_le_div hn_pos).mpr hn_le
    rw [Real.posLog_eq_log hdiv]
  · intro n hn hnot
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hgt : ⌊X⌋₊ < n := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn.1.1, Nat.le_of_not_lt hle⟩, hn.2⟩)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1.1
    have hXlt : X < (n : ℝ) := Nat.lt_of_floor_lt hgt
    have hdiv_le : |X / (n : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos hX hn_pos)]
      exact (div_le_one hn_pos).mpr hXlt.le
    rw [(Real.posLog_eq_zero_iff _).mpr hdiv_le, zero_pow hk0, mul_zero]

/-- `checkMoebiusSum q k X σ` depends on `q` only through the prime divisors of `q`. -/
theorem checkMoebiusSum_congr_coprime {q₁ q₂ : ℕ} (k : ℕ) (X σ : ℝ)
    (h : ∀ p, p.Prime → (p ∣ q₁ ↔ p ∣ q₂)) :
    checkMoebiusSum q₁ k X σ = checkMoebiusSum q₂ k X σ := by
  simp only [checkMoebiusSum_apply]
  congr 1
  ext n
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor <;> intro hcop
  · refine Nat.coprime_of_dvd fun p hp hpn hpq₂ ↦ ?_
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn ((h p hp).mpr hpq₂))
  · refine Nat.coprime_of_dvd fun p hp hpn hpq₁ ↦ ?_
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn ((h p hp).mp hpq₁))

/-! ### 2. Prime-factor recurrence and modulus extension -/

/-- Prime-factor recurrence: if $p$ is prime and $p \nmid r$, then for every $X > 0$,
$\check{m}_{p r}^{(k)}(X, \sigma) = \check{m}_r^{(k)}(X, \sigma) +
  p^{-\sigma} \check{m}_{p r}^{(k)}(X / p, \sigma)$. -/
theorem checkMoebiusSum_mul_prime_of_not_dvd {r p : ℕ} (hp : p.Prime) (hpnd : ¬ p ∣ r)
    (k : ℕ) {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    checkMoebiusSum (p * r) k X σ =
      checkMoebiusSum r k X σ + (p : ℝ) ^ (-σ) * checkMoebiusSum (p * r) k (X / (p : ℝ)) σ := by
  set term : ℕ → ℝ := fun n ↦ (μ n : ℝ) / (n : ℝ) ^ σ * Real.log (X / (n : ℝ)) ^ k
  have hpr_cop : p.Coprime r := hp.coprime_iff_not_dvd.mpr hpnd
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · r)) (Nat.Coprime · p) term).symm
  have hleft :
      ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · r)).filter (Nat.Coprime · p) =
        (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · (p * r)) := by
    ext n
    simp only [Finset.mem_filter, and_assoc, Nat.coprime_mul_iff_right]
    tauto
  rw [hleft] at hsplit
  have hright :
      ∑ n ∈ ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · r)).filter (fun n ↦ ¬ n.Coprime p),
          term n =
        -(p : ℝ) ^ (-σ) * checkMoebiusSum (p * r) k (X / (p : ℝ)) σ := by
    set S₁ := ((Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · r)).filter (fun n ↦ ¬ n.Coprime p)
    have hsqsplit := (Finset.sum_filter_add_sum_filter_not S₁ (fun n ↦ p ^ 2 ∣ n) term).symm
    have hsq_zero : ∑ n ∈ S₁.filter (fun n ↦ p ^ 2 ∣ n), term n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hdvd2 : p * p ∣ n := by simpa [sq] using (Finset.mem_filter.mp hn).2
      have hnsq : ¬ Squarefree n := fun hsf ↦ hp.not_isUnit (hsf p hdvd2)
      simp [term, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [hsq_zero, zero_add] at hsqsplit
    rw [hsqsplit, checkMoebiusSum_apply, Finset.mul_sum]
    symm
    refine Finset.sum_bij' (fun m _ ↦ p * m) (fun n _ ↦ n / p) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_right] at hm
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hm_fl : (m : ℝ) ≤ (⌊X / (p : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm.1.2
      have hm_le : (m : ℝ) ≤ X / (p : ℝ) := hm_fl.trans (Nat.floor_le (div_pos hX hp_pos).le)
      have hpm_le : p * m ≤ ⌊X⌋₊ := by
        refine Nat.le_floor ?_
        calc ((p * m : ℕ) : ℝ) = (p : ℝ) * (m : ℝ) := by push_cast; ring
          _ ≤ (p : ℝ) * (X / (p : ℝ)) := by gcongr
          _ = X := mul_div_cancel₀ X hp_pos.ne'
      have hpm_pos : 1 ≤ p * m := Nat.mul_pos hp.pos hm.1.1
      have hpm_r : (p * m).Coprime r := hpr_cop.mul_left hm.2.2
      have hnot_cop : ¬ (p * m).Coprime p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact not_not.mpr (dvd_mul_right p m)
      have hnot_sq : ¬ p ^ 2 ∣ p * m := by
        rw [sq, mul_dvd_mul_iff_left hp.ne_zero]
        exact hp.coprime_iff_not_dvd.mp hm.2.1.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpm_pos, hpm_le⟩, hpm_r⟩, hnot_cop⟩, hnot_sq⟩
    · intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_filter.mp hn1.1
      have hn3 := Finset.mem_filter.mp hn2.1
      have hnI := Finset.mem_Icc.mp hn3.1
      have hpn : p ∣ n := by
        by_contra hnd
        exact hn2.2 (hp.coprime_iff_not_dvd.mpr hnd).symm
      obtain ⟨m, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left m hp.pos]
      have hm_pos : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hnI
        · omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hm_le : m ≤ ⌊X / (p : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀' hp_pos]
        have hpm_fl : ((p * m : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hnI.2
        have hpm_X : ((p * m : ℕ) : ℝ) ≤ X := hpm_fl.trans (Nat.floor_le hX.le)
        simpa [Nat.cast_mul] using hpm_X
      have hnd_m : ¬ p ∣ m := by
        intro hpm
        exact hn1.2 (by rw [sq]; exact mul_dvd_mul_left p hpm)
      have hm_p : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hnd_m).symm
      have hm_r : m.Coprime r := (Nat.coprime_mul_iff_left.mp hn3.2).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, Nat.coprime_mul_iff_right.mpr ⟨hm_p, hm_r⟩⟩
    · intro m _
      exact Nat.mul_div_cancel_left m hp.pos
    · intro n hn
      have hn2 := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
      have hpn : p ∣ n := by
        by_contra hnd
        exact hn2.2 (hp.coprime_iff_not_dvd.mpr hnd).symm
      exact Nat.mul_div_cancel' hpn
    · intro m hm
      rw [Finset.mem_filter, Nat.coprime_mul_iff_right] at hm
      have hcop_pm : p.Coprime m := hm.2.1.symm
      have hmu : (μ (p * m) : ℝ) = -(μ m : ℝ) := by
        have hm1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pm
        rw [ArithmeticFunction.moebius_apply_prime hp] at hm1
        exact_mod_cast (by omega : μ (p * m) = -μ m)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hpow : ((p * m : ℕ) : ℝ) ^ σ = (p : ℝ) ^ σ * (m : ℝ) ^ σ := by
        rw [Nat.cast_mul, Real.mul_rpow hp_pos.le (Nat.cast_nonneg m)]
      have hp_inv : ((p : ℝ) ^ σ)⁻¹ = (p : ℝ) ^ (-σ) := (Real.rpow_neg hp_pos.le σ).symm
      have hdiv : X / ((p * m : ℕ) : ℝ) = (X / (p : ℝ)) / (m : ℝ) := by
        rw [Nat.cast_mul, div_div]
      simp only [term, hmu, hpow, hdiv]
      rw [neg_div, div_mul_eq_div_div, div_eq_mul_inv (μ m : ℝ) ((p : ℝ) ^ σ), hp_inv]
      ring
  have hr_eq : checkMoebiusSum r k X σ =
      checkMoebiusSum (p * r) k X σ -
        (p : ℝ) ^ (-σ) * checkMoebiusSum (p * r) k (X / (p : ℝ)) σ := by
    rw [checkMoebiusSum_apply, hsplit, checkMoebiusSum_apply, hright]
    ring
  linarith

private lemma lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma checkMoebiusSum_mul_prime_eq_sum {r p : ℕ} (hp : p.Prime) (hpnd : ¬ p ∣ r)
    (k : ℕ) {X : ℝ} (hX : 0 < X) (σ : ℝ) :
    checkMoebiusSum (p * r) k X σ =
      ∑ j ∈ Finset.range (⌊X⌋₊ + 1),
        ((p : ℝ) ^ (-σ)) ^ j * checkMoebiusSum r k (X / (p : ℝ) ^ j) σ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hiter : ∀ M : ℕ,
      checkMoebiusSum (p * r) k X σ =
        (∑ j ∈ Finset.range (M + 1),
          ((p : ℝ) ^ (-σ)) ^ j * checkMoebiusSum r k (X / (p : ℝ) ^ j) σ) +
          ((p : ℝ) ^ (-σ)) ^ (M + 1) *
            checkMoebiusSum (p * r) k (X / (p : ℝ) ^ (M + 1)) σ := by
    intro M
    induction M with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, div_one,
        one_mul]
      exact checkMoebiusSum_mul_prime_of_not_dvd hp hpnd k hX σ
    | succ M ih =>
      have hXp : 0 < X / (p : ℝ) ^ (M + 1) := div_pos hX (pow_pos hp_pos _)
      have hstep := checkMoebiusSum_mul_prime_of_not_dvd hp hpnd k hXp σ
      have hdiv : X / (p : ℝ) ^ (M + 1) / (p : ℝ) = X / (p : ℝ) ^ (M + 2) := by
        rw [div_div, ← pow_succ]
      rw [hdiv] at hstep
      rw [ih, hstep, Finset.sum_range_succ (n := M + 1)]
      ring
  rw [hiter ⌊X⌋₊]
  have hlt1 : X / (p : ℝ) ^ (⌊X⌋₊ + 1) < 1 := by
    rw [div_lt_one (pow_pos hp_pos _)]
    have hXlt : X < ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one X
    have h2pow : (⌊X⌋₊ + 1 : ℕ) < 2 ^ (⌊X⌋₊ + 1) := lt_two_pow_self (⌊X⌋₊ + 1)
    have hppow : (2 : ℝ) ^ (⌊X⌋₊ + 1) ≤ (p : ℝ) ^ (⌊X⌋₊ + 1) := by
      gcongr
      exact_mod_cast hp.two_le
    have hnat : ((⌊X⌋₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (⌊X⌋₊ + 1) := by exact_mod_cast h2pow
    linarith
  rw [checkMoebiusSum_eq_zero_of_lt_one (p * r) k hlt1 σ, mul_zero, add_zero]

private lemma totient_ratio_eq_inv_prod {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) = (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by
  have htot : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← eulerTotientR_one_eq, eulerTotientR_apply, Real.rpow_one]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [htot, div_mul_eq_div_div, div_self hq_ne, one_div]

private lemma exists_prime_pow_compl {q p : ℕ} (hq : 1 ≤ q) (hp_mem : p ∈ q.primeFactors) :
    ∃ r : ℕ, 1 ≤ r ∧ ¬ p ∣ r ∧ r.primeFactors = q.primeFactors.erase p ∧
      (∀ k : ℕ, ∀ X σ : ℝ, checkMoebiusSum q k X σ = checkMoebiusSum (p * r) k X σ) ∧
      (q : ℝ) / (q.totient : ℝ) = (1 - (p : ℝ)⁻¹)⁻¹ * ((r : ℝ) / (r.totient : ℝ)) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hsplit : ∀ m : ℕ, 1 ≤ m → ∃ e r : ℕ, 1 ≤ r ∧ ¬ p ∣ r ∧ m = p ^ e * r := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1
      by_cases hpm : p ∣ m
      · obtain ⟨m', rfl⟩ := hpm
        have hm'1 : 1 ≤ m' := by
          rcases eq_or_ne m' 0 with rfl | hm'0
          · simp at hm1
          · omega
        have hm'_lt : m' < p * m' := by
          have hp2 := hp.two_le
          nlinarith
        obtain ⟨e, r, hr1, hpnd, rfl⟩ := ih m' hm'_lt hm'1
        refine ⟨e + 1, r, hr1, hpnd, ?_⟩
        rw [pow_succ']
        ring
      · exact ⟨0, m, hm1, hpm, by simp⟩
  obtain ⟨e, r, hr1, hpnd, hq_eq⟩ := hsplit q hq
  have he1 : 1 ≤ e := by
    rcases eq_or_ne e 0 with rfl | he0
    · simp only [pow_zero, one_mul] at hq_eq
      exact absurd (hq_eq ▸ Nat.dvd_of_mem_primeFactors hp_mem) hpnd
    · omega
  have hpf_r : r.primeFactors = q.primeFactors.erase p := by
    ext s
    simp only [Nat.mem_primeFactors, Finset.mem_erase]
    constructor
    · rintro ⟨hs, hsr, _⟩
      have hsq : s ∣ q := hq_eq.symm ▸ dvd_mul_of_dvd_right hsr _
      have hsne : s ≠ p := fun hEq ↦ hpnd (hEq ▸ hsr)
      exact ⟨hsne, hs, hsq, by omega⟩
    · rintro ⟨hsne, hs, hsq, _⟩
      rw [hq_eq, hs.dvd_mul] at hsq
      rcases hsq with hspow | hsr
      · exfalso
        have hps : p = s := (hp.dvd_iff_eq hs.ne_one).mp (hs.dvd_of_dvd_pow hspow)
        exact hsne hps.symm
      · exact ⟨hs, hsr, by omega⟩
  have hcongr : ∀ k : ℕ, ∀ X σ : ℝ,
      checkMoebiusSum q k X σ = checkMoebiusSum (p * r) k X σ := by
    intro k X σ
    refine checkMoebiusSum_congr_coprime k X σ fun s hs ↦ ?_
    rw [hq_eq, hs.dvd_mul, hs.dvd_mul]
    constructor
    · rintro (hspow | hsr)
      · exact Or.inl (hs.dvd_of_dvd_pow hspow)
      · exact Or.inr hsr
    · rintro (hsp | hsr)
      · exact Or.inl (dvd_trans hsp (dvd_pow_self p (by omega)))
      · exact Or.inr hsr
  have htot_step :
      (q : ℝ) / (q.totient : ℝ) = (1 - (p : ℝ)⁻¹)⁻¹ * ((r : ℝ) / (r.totient : ℝ)) := by
    rw [totient_ratio_eq_inv_prod hq, totient_ratio_eq_inv_prod hr1, hpf_r]
    have hins : insert p (q.primeFactors.erase p) = q.primeFactors := Finset.insert_erase hp_mem
    conv_lhs => rw [← hins]
    rw [Finset.prod_insert (Finset.notMem_erase p _), mul_inv]
  exact ⟨r, hr1, hpnd, hpf_r, hcongr, htot_step⟩

private lemma checkMoebiusSum_nonneg_of_one {k : ℕ} {σ : ℝ}
    (h1 : ∀ Y : ℝ, 0 ≤ checkMoebiusSum 1 k Y σ) :
    ∀ {q : ℕ}, 1 ≤ q → ∀ X : ℝ, 0 ≤ checkMoebiusSum q k X σ := by
  suffices hcard : ∀ c : ℕ, ∀ {q : ℕ}, 1 ≤ q → q.primeFactors.card = c →
      ∀ X : ℝ, 0 ≤ checkMoebiusSum q k X σ by
    intro q hq X
    exact hcard q.primeFactors.card hq rfl X
  intro c
  induction c with
  | zero =>
    intro q hq hcard X
    have hq1 : q = 1 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
      have hpos : 0 < q.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hq1
    exact h1 X
  | succ c ih =>
    intro q hq hcard X
    rcases lt_or_ge X 1 with hX1 | hX1
    · rw [checkMoebiusSum_eq_zero_of_lt_one q k hX1 σ]
    · obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < q.primeFactors.card)
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      obtain ⟨r, hr1, hpnd, hpf_r, hcongr, _⟩ := exists_prime_pow_compl hq hp_mem
      have hrcard : r.primeFactors.card = c := by
        rw [hpf_r, Finset.card_erase_of_mem hp_mem]
        omega
      rw [hcongr k X σ, checkMoebiusSum_mul_prime_eq_sum hp hpnd k (by linarith) σ]
      refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (ih hr1 hrcard _)
      exact pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _) j

/-- Modulus extension for upper bounds on `checkMoebiusSum`: if $g$ is non-negative and monotone
on $[1, \infty)$ and bounds $\check{m}_1^{(k)}(Y, \sigma)$ for all $Y \ge 1$ (with $\sigma \ge 1$),
then $\check{m}_q^{(k)}(X, \sigma) \le \frac{q}{\varphi(q)} g(X)$ for all $q \ge 1$ and $X \ge 1$.
-/
theorem checkMoebiusSum_le_totient_mul_of_one {k : ℕ} {σ : ℝ} (hσ : 1 ≤ σ)
    {g : ℝ → ℝ} (hg_nn : ∀ X : ℝ, 1 ≤ X → 0 ≤ g X)
    (hg_mono : ∀ {Y X : ℝ}, 1 ≤ Y → Y ≤ X → g Y ≤ g X)
    (h1 : ∀ Y : ℝ, 1 ≤ Y → checkMoebiusSum 1 k Y σ ≤ g Y)
    {q : ℕ} (hq : 1 ≤ q) {X : ℝ} (hX : 1 ≤ X) :
    checkMoebiusSum q k X σ ≤ ((q : ℝ) / (q.totient : ℝ)) * g X := by
  suffices hcard : ∀ c : ℕ, ∀ {q' : ℕ}, 1 ≤ q' → q'.primeFactors.card = c →
      ∀ {X' : ℝ}, 1 ≤ X' → checkMoebiusSum q' k X' σ ≤ ((q' : ℝ) / (q'.totient : ℝ)) * g X' from
    hcard q.primeFactors.card hq rfl hX
  intro c
  induction c with
  | zero =>
    intro q' hq' hcard X' hX'
    have hq1 : q' = 1 := by
      by_contra hne
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne
      have hmem : p ∈ q'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
      have hpos : 0 < q'.primeFactors.card := Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    subst hq1
    simpa using h1 X' hX'
  | succ c ih =>
    intro q' hq' hcard X' hX'
    obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by omega : 0 < q'.primeFactors.card)
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    obtain ⟨r, hr1, hpnd, hpf_r, hcongr, htot_step⟩ := exists_prime_pow_compl hq' hp_mem
    have hrcard : r.primeFactors.card = c := by
      rw [hpf_r, Finset.card_erase_of_mem hp_mem]
      omega
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h1sub_pos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
    have htot_r_nn : 0 ≤ (r : ℝ) / (r.totient : ℝ) :=
      div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg _)
    rw [hcongr k X' σ, checkMoebiusSum_mul_prime_eq_sum hp hpnd k (by linarith) σ, htot_step]
    have hterm_le : ∀ j ∈ Finset.range (⌊X'⌋₊ + 1),
        ((p : ℝ) ^ (-σ)) ^ j * checkMoebiusSum r k (X' / (p : ℝ) ^ j) σ ≤
          ((p : ℝ)⁻¹) ^ j * (((r : ℝ) / (r.totient : ℝ)) * g X') := by
      intro j _
      rcases lt_or_ge (X' / (p : ℝ) ^ j) 1 with hjlt | hjge
      · rw [checkMoebiusSum_eq_zero_of_lt_one r k hjlt σ, mul_zero]
        exact mul_nonneg (pow_nonneg (by positivity) j) (mul_nonneg htot_r_nn (hg_nn X' hX'))
      · have hp_rpow : (p : ℝ) ^ (-σ) ≤ (p : ℝ)⁻¹ := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hpow_le : ((p : ℝ) ^ (-σ)) ^ j ≤ ((p : ℝ)⁻¹) ^ j :=
          pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hp_rpow j
        have hXdiv_le : X' / (p : ℝ) ^ j ≤ X' :=
          div_le_self (by linarith) (one_le_pow₀ (by linarith))
        have hr_le : checkMoebiusSum r k (X' / (p : ℝ) ^ j) σ ≤
            ((r : ℝ) / (r.totient : ℝ)) * g X' :=
          (ih hr1 hrcard hjge).trans
            (mul_le_mul_of_nonneg_left (hg_mono hjge hXdiv_le) htot_r_nn)
        rcases le_or_gt 0 (checkMoebiusSum r k (X' / (p : ℝ) ^ j) σ) with hcm_nn | hcm_neg
        · exact mul_le_mul hpow_le hr_le hcm_nn (pow_nonneg (by positivity) j)
        · have hneg :
              ((p : ℝ) ^ (-σ)) ^ j * checkMoebiusSum r k (X' / (p : ℝ) ^ j) σ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
              (pow_nonneg (Real.rpow_nonneg (by linarith) _) j) hcm_neg.le
          exact hneg.trans
            (mul_nonneg (pow_nonneg (by positivity) j) (mul_nonneg htot_r_nn (hg_nn X' hX')))
    have hgeom : ∑ j ∈ Finset.range (⌊X'⌋₊ + 1), ((p : ℝ)⁻¹) ^ j ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hmul := geom_sum_mul_neg (p : ℝ)⁻¹ (⌊X'⌋₊ + 1)
      have hpow_nn : 0 ≤ ((p : ℝ)⁻¹) ^ (⌊X'⌋₊ + 1) := pow_nonneg (by positivity) _
      have hprod_le : (∑ j ∈ Finset.range (⌊X'⌋₊ + 1), ((p : ℝ)⁻¹) ^ j) * (1 - (p : ℝ)⁻¹) ≤ 1 := by
        linarith
      calc ∑ j ∈ Finset.range (⌊X'⌋₊ + 1), ((p : ℝ)⁻¹) ^ j
          = ((∑ j ∈ Finset.range (⌊X'⌋₊ + 1), ((p : ℝ)⁻¹) ^ j) * (1 - (p : ℝ)⁻¹)) *
              (1 - (p : ℝ)⁻¹)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ h1sub_pos.ne', mul_one]
        _ ≤ 1 * (1 - (p : ℝ)⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_right hprod_le (inv_pos.mpr h1sub_pos).le
        _ = (1 - (p : ℝ)⁻¹)⁻¹ := one_mul _
    calc ∑ j ∈ Finset.range (⌊X'⌋₊ + 1),
            ((p : ℝ) ^ (-σ)) ^ j * checkMoebiusSum r k (X' / (p : ℝ) ^ j) σ
        ≤ ∑ j ∈ Finset.range (⌊X'⌋₊ + 1),
            ((p : ℝ)⁻¹) ^ j * (((r : ℝ) / (r.totient : ℝ)) * g X') :=
          Finset.sum_le_sum hterm_le
      _ = (∑ j ∈ Finset.range (⌊X'⌋₊ + 1), ((p : ℝ)⁻¹) ^ j) *
            (((r : ℝ) / (r.totient : ℝ)) * g X') := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * (((r : ℝ) / (r.totient : ℝ)) * g X') :=
          mul_le_mul_of_nonneg_right hgeom (mul_nonneg htot_r_nn (hg_nn X' hX'))
      _ = (1 - (p : ℝ)⁻¹)⁻¹ * ((r : ℝ) / (r.totient : ℝ)) * g X' := (mul_assoc _ _ _).symm

/-! ### 3. Continuity and logarithmic / Laplace integral identities -/

private lemma posLog_exp_div_eq_max {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    Real.posLog (Real.exp v / (n : ℝ)) = max 0 (v - Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiv_pos : 0 < Real.exp v / (n : ℝ) := div_pos (Real.exp_pos v) hn_pos
  rcases le_or_gt v (Real.log (n : ℝ)) with hle | hgt
  · have hexp_le : Real.exp v ≤ (n : ℝ) := by
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr hle
    have habs : |Real.exp v / (n : ℝ)| ≤ 1 := by
      rw [abs_of_pos hdiv_pos]
      exact (div_le_one hn_pos).mpr hexp_le
    rw [(Real.posLog_eq_zero_iff _).mpr habs, max_eq_left (by linarith)]
  · have hexp_ge : (n : ℝ) ≤ Real.exp v := by
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr hgt.le
    have habs : 1 ≤ |Real.exp v / (n : ℝ)| := by
      rw [abs_of_pos hdiv_pos]
      exact (one_le_div hn_pos).mpr hexp_ge
    rw [Real.posLog_eq_log habs, Real.log_div (Real.exp_pos v).ne' hn_pos.ne', Real.log_exp,
      max_eq_right (by linarith)]

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun v ↦ ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i₀ s hi₀ ih =>
    simp only [Finset.sum_insert hi₀]
    exact (hf i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset_cont {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ v in a..b, ∑ i ∈ s, f i v) = ∑ i ∈ s, ∫ v in a..b, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have hf₀ : Continuous (f i₀) := hf i₀ (Finset.mem_insert_self i₀ s)
    have hfs : Continuous (fun v ↦ ∑ i ∈ s, f i v) :=
      continuous_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hi₀]
    rw [intervalIntegral.integral_add (hf₀.intervalIntegrable a b)
      (hfs.intervalIntegrable a b), ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- For $k \ge 1$ and $U \ge 0$, `v ↦ checkMoebiusSum q k (Real.exp v) σ` is continuous on
`Set.uIcc 0 U`. -/
theorem continuousOn_checkMoebiusSum_exp (q : ℕ) {k : ℕ} (hk : 1 ≤ k) {U : ℝ} (hU : 0 ≤ U)
    (σ : ℝ) :
    ContinuousOn (fun v ↦ checkMoebiusSum q k (Real.exp v) σ) (Set.uIcc 0 U) := by
  set N := ⌊Real.exp U⌋₊
  set S := (Finset.Icc 1 N).filter (Nat.Coprime · q)
  have hcont : Continuous
      (fun v ↦ ∑ n ∈ S, (μ n : ℝ) / (n : ℝ) ^ σ * max 0 (v - Real.log (n : ℝ)) ^ k) :=
    continuous_sum_finset S fun _ _ ↦
      continuous_const.mul ((continuous_const.max (continuous_id.sub continuous_const)).pow k)
  refine hcont.continuousOn.congr fun v hv ↦ ?_
  rw [Set.uIcc_of_le hU, Set.mem_Icc] at hv
  have hfl : ⌊Real.exp v⌋₊ ≤ N := Nat.floor_mono (Real.exp_le_exp.mpr hv.2)
  rw [checkMoebiusSum_eq_sum_posLog q hk (Real.exp_pos v) hfl σ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [posLog_exp_div_eq_max (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 v]

private lemma integral_max_pow_mul_kernel {k : ℕ} (hk : 1 ≤ k) {u U : ℝ} (hu0 : 0 ≤ u)
    (huU : u ≤ U) {w G : ℝ → ℝ} (hw : Continuous w)
    (hderiv : ∀ v ∈ Set.uIcc u U, HasDerivAt G ((v - u) ^ k * w v) v) :
    (∫ v in (0 : ℝ)..U, max 0 (v - u) ^ k * w v) = G U - G u := by
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun v ↦ max 0 (v - u) ^ k * w v) :=
    ((continuous_const.max (continuous_id.sub continuous_const)).pow k).mul hw
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 u)
    (hcont.intervalIntegrable u U)]
  have hzero : (∫ v in (0 : ℝ)..u, max 0 (v - u) ^ k * w v) = 0 := by
    have hcongr : Set.EqOn (fun v ↦ max 0 (v - u) ^ k * w v) (fun _ ↦ 0) (Set.uIcc 0 u) := by
      intro v hv
      dsimp only
      rw [Set.uIcc_of_le hu0, Set.mem_Icc] at hv
      rw [max_eq_left (by linarith [hv.2]), zero_pow hk0, zero_mul]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  have hright : (∫ v in u..U, max 0 (v - u) ^ k * w v) = G U - G u := by
    have hcongr : Set.EqOn (fun v ↦ max 0 (v - u) ^ k * w v)
        (fun v ↦ (v - u) ^ k * w v) (Set.uIcc u U) := by
      intro v hv
      dsimp only
      rw [Set.uIcc_of_le huU, Set.mem_Icc] at hv
      rw [max_eq_right (by linarith [hv.1])]
    rw [intervalIntegral.integral_congr hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((((continuous_id.sub continuous_const).pow k).mul hw).intervalIntegrable u U)
  rw [hzero, zero_add, hright]

/-- Logarithmic integral recurrence: for $k \ge 1$ and $U \ge 0$,
$\check{m}_q^{(k+1)}(e^U, \sigma) = (k + 1) \int_0^U \check{m}_q^{(k)}(e^v, \sigma)\,dv$. -/
theorem checkMoebiusSum_succ_eq_integral (q : ℕ) {k : ℕ} (hk : 1 ≤ k) {U : ℝ} (hU : 0 ≤ U)
    (σ : ℝ) :
    checkMoebiusSum q (k + 1) (Real.exp U) σ =
      ((k + 1 : ℕ) : ℝ) * ∫ v in (0 : ℝ)..U, checkMoebiusSum q k (Real.exp v) σ := by
  set N := ⌊Real.exp U⌋₊
  set S := (Finset.Icc 1 N).filter (Nat.Coprime · q)
  have hcongr : Set.EqOn (fun v ↦ checkMoebiusSum q k (Real.exp v) σ)
      (fun v ↦ ∑ n ∈ S, (μ n : ℝ) / (n : ℝ) ^ σ * max 0 (v - Real.log (n : ℝ)) ^ k)
      (Set.uIcc 0 U) := by
    intro v hv
    dsimp only
    rw [Set.uIcc_of_le hU, Set.mem_Icc] at hv
    have hfl : ⌊Real.exp v⌋₊ ≤ N := Nat.floor_mono (Real.exp_le_exp.mpr hv.2)
    rw [checkMoebiusSum_eq_sum_posLog q hk (Real.exp_pos v) hfl σ]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [posLog_exp_div_eq_max (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 v]
  rw [intervalIntegral.integral_congr hcongr,
    integral_sum_finset_cont S
      (f := fun n v ↦ (μ n : ℝ) / (n : ℝ) ^ σ * max 0 (v - Real.log (n : ℝ)) ^ k)
      (fun _ _ ↦ continuous_const.mul
        ((continuous_const.max (continuous_id.sub continuous_const)).pow k)) 0 U,
    Finset.mul_sum, checkMoebiusSum_eq_sum_posLog q (by omega) (Real.exp_pos U) le_rfl σ]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnI.1
  rw [posLog_exp_div_eq_max hnI.1 U]
  have hu0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hnI.1)
  have huU : Real.log (n : ℝ) ≤ U := by
    have hn_fl : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnI.2
    have hn_le : (n : ℝ) ≤ Real.exp U := hn_fl.trans (Nat.floor_le (Real.exp_pos U).le)
    simpa using Real.log_le_log hn_pos hn_le
  have hterm :
      (∫ v in (0 : ℝ)..U,
        (μ n : ℝ) / (n : ℝ) ^ σ * max 0 (v - Real.log (n : ℝ)) ^ k) =
        (μ n : ℝ) / (n : ℝ) ^ σ *
          ((U - Real.log (n : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hw1 : (∫ v in (0 : ℝ)..U, max 0 (v - Real.log (n : ℝ)) ^ k) =
        ∫ v in (0 : ℝ)..U, max 0 (v - Real.log (n : ℝ)) ^ k * 1 := by simp
    rw [hw1, integral_max_pow_mul_kernel hk hu0 huU continuous_const (G := fun v ↦
      (v - Real.log (n : ℝ)) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))]
    · simp
    · intro v _
      have hd := ((hasDerivAt_id' v).sub_const (Real.log (n : ℝ))).pow (k + 1)
      have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact ((hd.div_const ((k + 1 : ℕ) : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Nat.add_sub_cancel]; field_simp [hk_ne])
  rw [hterm, max_eq_right (by linarith)]
  have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hk_ne]

/-- First-order exponent-shift integral identity: for $U \ge 0$ and $\varepsilon \in \mathbb{R}$,
$\check{m}_q^{(1)}(e^U, 1 + \varepsilon) = e^{-\varepsilon U} \check{m}_q^{(1)}(e^U, 1) +
  \int_0^U \varepsilon e^{-\varepsilon v}(2 + \varepsilon(U - v)) \check{m}_q^{(1)}(e^v, 1)\,dv$. -/
theorem checkMoebiusSum_one_add_eq (q : ℕ) {U : ℝ} (hU : 0 ≤ U) (ε : ℝ) :
    checkMoebiusSum q 1 (Real.exp U) (1 + ε) =
      Real.exp (-ε * U) * checkMoebiusSum q 1 (Real.exp U) 1 +
        ∫ v in (0 : ℝ)..U,
          (ε * Real.exp (-ε * v) * (2 + ε * (U - v))) * checkMoebiusSum q 1 (Real.exp v) 1 := by
  set N := ⌊Real.exp U⌋₊
  set S := (Finset.Icc 1 N).filter (Nat.Coprime · q)
  set w : ℝ → ℝ := fun v ↦ ε * Real.exp (-ε * v) * (2 + ε * (U - v))
  have hw_cont : Continuous w := by fun_prop
  have hcongr : Set.EqOn (fun v ↦ w v * checkMoebiusSum q 1 (Real.exp v) 1)
      (fun v ↦ ∑ n ∈ S, (μ n : ℝ) / (n : ℝ) * (max 0 (v - Real.log (n : ℝ)) ^ 1 * w v))
      (Set.uIcc 0 U) := by
    intro v hv
    dsimp only
    rw [Set.uIcc_of_le hU, Set.mem_Icc] at hv
    have hfl : ⌊Real.exp v⌋₊ ≤ N := Nat.floor_mono (Real.exp_le_exp.mpr hv.2)
    rw [checkMoebiusSum_eq_sum_posLog q le_rfl (Real.exp_pos v) hfl 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Real.rpow_one, posLog_exp_div_eq_max (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 v]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    integral_sum_finset_cont S
      (f := fun n v ↦ (μ n : ℝ) / (n : ℝ) * (max 0 (v - Real.log (n : ℝ)) ^ 1 * w v))
      (fun _ _ ↦ continuous_const.mul
        (((continuous_const.max (continuous_id.sub continuous_const)).pow 1).mul hw_cont)) 0 U,
    checkMoebiusSum_eq_sum_posLog q le_rfl (Real.exp_pos U) le_rfl (1 + ε),
    checkMoebiusSum_eq_sum_posLog q le_rfl (Real.exp_pos U) le_rfl 1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnI.1
  set u := Real.log (n : ℝ)
  have hu0 : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hnI.1)
  have huU : u ≤ U := by
    have hn_fl : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnI.2
    have hn_le : (n : ℝ) ≤ Real.exp U := hn_fl.trans (Nat.floor_le (Real.exp_pos U).le)
    simpa [u] using Real.log_le_log hn_pos hn_le
  rw [posLog_exp_div_eq_max hnI.1 U, Real.rpow_one, intervalIntegral.integral_const_mul]
  have hint :
      (∫ v in (0 : ℝ)..U, max 0 (v - u) ^ 1 * w v) =
        (-Real.exp (-ε * U) * ((U - u) * (1 + ε * (U - U)) + (U - U))) -
          (-Real.exp (-ε * u) * ((u - u) * (1 + ε * (U - u)) + (U - u))) := by
    refine integral_max_pow_mul_kernel (k := 1) le_rfl hu0 huU hw_cont
      (G := fun v ↦ -Real.exp (-ε * v) * ((v - u) * (1 + ε * (U - v)) + (U - v))) ?_
    intro v _
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-ε * x)) (-ε * Real.exp (-ε * v)) v :=
      (((hasDerivAt_id' v).const_mul (-ε)).exp).congr_deriv (by ring)
    have hpoly_d :=
      (((hasDerivAt_id' v).sub_const u).mul
        ((hasDerivAt_const v 1).add
          (((hasDerivAt_const v U).sub (hasDerivAt_id' v)).const_mul ε))).add
        ((hasDerivAt_const v U).sub (hasDerivAt_id' v))
    refine ((hexp_d.neg.mul hpoly_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, pow_one, neg_mul]
    ring
  rw [hint, max_eq_right (by linarith)]
  have hn_pow : (n : ℝ) ^ (1 + ε) = (n : ℝ) * Real.exp (ε * u) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos]
    dsimp only [u]
    congr 2
    ring
  have hexp_inv : Real.exp (-ε * u) = (Real.exp (ε * u))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hn_pow]
  simp only [sub_self, zero_mul, zero_add, add_zero, pow_one, hexp_inv]
  dsimp only [u] at *
  field_simp [hn_pos.ne', (Real.exp_pos (ε * Real.log (n : ℝ))).ne']
  ring

/-- Second-order exponent-shift integral identity: for $U \ge 0$ and $\varepsilon \in \mathbb{R}$,
$\check{m}_q^{(2)}(e^U, 1 + \varepsilon) = e^{-\varepsilon U} \check{m}_q^{(2)}(e^U, 1) +
  \frac{1}{2} \int_0^U \varepsilon e^{-\varepsilon v}(6 + 6\varepsilon(U - v) +
  \varepsilon^2(U - v)^2) \check{m}_q^{(2)}(e^v, 1)\,dv$. -/
theorem checkMoebiusSum_two_one_add_eq (q : ℕ) {U : ℝ} (hU : 0 ≤ U) (ε : ℝ) :
    checkMoebiusSum q 2 (Real.exp U) (1 + ε) =
      Real.exp (-ε * U) * checkMoebiusSum q 2 (Real.exp U) 1 +
        (1 / 2 : ℝ) * ∫ v in (0 : ℝ)..U,
          (ε * Real.exp (-ε * v) * (6 + 6 * ε * (U - v) + ε ^ 2 * (U - v) ^ 2)) *
            checkMoebiusSum q 2 (Real.exp v) 1 := by
  set N := ⌊Real.exp U⌋₊
  set S := (Finset.Icc 1 N).filter (Nat.Coprime · q)
  set w : ℝ → ℝ := fun v ↦ ε * Real.exp (-ε * v) * (6 + 6 * ε * (U - v) + ε ^ 2 * (U - v) ^ 2)
  have hw_cont : Continuous w := by fun_prop
  have hcongr : Set.EqOn (fun v ↦ w v * checkMoebiusSum q 2 (Real.exp v) 1)
      (fun v ↦ ∑ n ∈ S, (μ n : ℝ) / (n : ℝ) * (max 0 (v - Real.log (n : ℝ)) ^ 2 * w v))
      (Set.uIcc 0 U) := by
    intro v hv
    dsimp only
    rw [Set.uIcc_of_le hU, Set.mem_Icc] at hv
    have hfl : ⌊Real.exp v⌋₊ ≤ N := Nat.floor_mono (Real.exp_le_exp.mpr hv.2)
    rw [checkMoebiusSum_eq_sum_posLog q (by omega) (Real.exp_pos v) hfl 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Real.rpow_one, posLog_exp_div_eq_max (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1 v]
    ring
  rw [intervalIntegral.integral_congr hcongr,
    integral_sum_finset_cont S
      (f := fun n v ↦ (μ n : ℝ) / (n : ℝ) * (max 0 (v - Real.log (n : ℝ)) ^ 2 * w v))
      (fun _ _ ↦ continuous_const.mul
        (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).mul hw_cont)) 0 U,
    Finset.mul_sum, checkMoebiusSum_eq_sum_posLog q (by omega) (Real.exp_pos U) le_rfl (1 + ε),
    checkMoebiusSum_eq_sum_posLog q (by omega) (Real.exp_pos U) le_rfl 1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnI.1
  set u := Real.log (n : ℝ)
  have hu0 : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hnI.1)
  have huU : u ≤ U := by
    have hn_fl : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnI.2
    have hn_le : (n : ℝ) ≤ Real.exp U := hn_fl.trans (Nat.floor_le (Real.exp_pos U).le)
    simpa [u] using Real.log_le_log hn_pos hn_le
  rw [posLog_exp_div_eq_max hnI.1 U, Real.rpow_one, intervalIntegral.integral_const_mul]
  set G : ℝ → ℝ := fun v ↦ -Real.exp (-ε * v) *
    ((v - u) ^ 2 * (2 + 4 * ε * (U - v) + ε ^ 2 * (U - v) ^ 2) +
      (v - u) * (4 * (U - v) + 2 * ε * (U - v) ^ 2) + 2 * (U - v) ^ 2)
  have hint : (∫ v in (0 : ℝ)..U, max 0 (v - u) ^ 2 * w v) = G U - G u := by
    refine integral_max_pow_mul_kernel (k := 2) (by norm_num) hu0 huU hw_cont (G := G) ?_
    intro v _
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-ε * x)) (-ε * Real.exp (-ε * v)) v :=
      (((hasDerivAt_id' v).const_mul (-ε)).exp).congr_deriv (by ring)
    have hv_u : HasDerivAt (fun x ↦ x - u) 1 v :=
      ((hasDerivAt_id' v).sub_const u).congr_deriv (by ring)
    have hU_v : HasDerivAt (fun x ↦ U - x) (-1) v :=
      ((hasDerivAt_const v U).sub (hasDerivAt_id' v)).congr_deriv (by ring)
    have hp1 := (((hasDerivAt_const v 2).add (hU_v.const_mul (4 * ε))).add
      ((hU_v.pow 2).const_mul (ε ^ 2)))
    have hp2 := (hU_v.const_mul 4).add ((hU_v.pow 2).const_mul (2 * ε))
    have hpoly_d := (((hv_u.pow 2).mul hp1).add (hv_u.mul hp2)).add ((hU_v.pow 2).const_mul 2)
    refine ((hexp_d.neg.mul hpoly_d).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [w, Pi.add_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, neg_mul]
    ring
  rw [hint, max_eq_right (by linarith)]
  have hn_pow : (n : ℝ) ^ (1 + ε) = (n : ℝ) * Real.exp (ε * u) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_def_of_pos hn_pos]
    dsimp only [u]
    congr 2
    ring
  have hexp_inv : Real.exp (-ε * u) = (Real.exp (ε * u))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  rw [hn_pow]
  dsimp only [G]
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, zero_add,
    hexp_inv]
  dsimp only [u] at *
  field_simp [hn_pos.ne', (Real.exp_pos (ε * Real.log (n : ℝ))).ne']
  ring

/-! ### 4. Möbius floor-sum identity and global non-negativity -/

private lemma sum_divisors_moebius_real {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (μ d : ℝ) = if m = 1 then 1 else 0 := by
  have h1 : ∑ d ∈ m.divisors, (μ d : ℝ) =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun a b ↦
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) b]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_ne : m / d ≠ 0 := by
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdle : d ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
      exact (Nat.div_pos hdle hd1).ne'
    simp [hq_ne]
  rw [h1, mul_comm, ArithmeticFunction.coe_zeta_mul_coe_moebius, ArithmeticFunction.one_apply]

private lemma sum_moebius_sum_floor_div {X : ℝ} (hX : 1 ≤ X) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊, w (n * j)) =
      w 1 := by
  set N := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX)
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun n ↦ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊)
    (f := fun p ↦ (μ p.1 : ℝ) * w (p.1 * p.2))]
  have hbij :
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun n ↦ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊),
          (μ p.1 : ℝ) * w (p.1 * p.2) =
        ∑ q ∈ (Finset.Icc 1 N).sigma (fun m ↦ m.divisors), (μ q.2 : ℝ) * w q.1 := by
    refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) (fun q _ ↦ ⟨q.2, q.1 / q.2⟩)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hp
      have hn_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.1.1
      have hj_fl : (p.2 : ℝ) ≤ (⌊X / (p.1 : ℝ)⌋₊ : ℝ) := by exact_mod_cast hp.2.2
      have hj_le : (p.2 : ℝ) ≤ X / (p.1 : ℝ) :=
        hj_fl.trans (Nat.floor_le (div_pos (by linarith) hn_pos).le)
      have hmul_le : p.1 * p.2 ≤ N := by
        refine Nat.le_floor ?_
        calc ((p.1 * p.2 : ℕ) : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by push_cast; ring
          _ ≤ (p.1 : ℝ) * (X / (p.1 : ℝ)) := by gcongr
          _ = X := mul_div_cancel₀ X hn_pos.ne'
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
          Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, Nat.one_le_iff_ne_zero.mp hmul_pos⟩⟩
    · intro q hq
      rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
      have hd1 : 1 ≤ q.2 := Nat.pos_of_dvd_of_pos hq.2.1 hq.1.1
      have hd_le : q.2 ≤ N := (Nat.le_of_dvd hq.1.1 hq.2.1).trans hq.1.2
      have hdiv1 : 1 ≤ q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2.1) hd1
      have hd_pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hd1
      have hdiv_le : q.1 / q.2 ≤ ⌊X / (q.2 : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        rw [le_div_iff₀' hd_pos]
        have hmul : q.2 * (q.1 / q.2) = q.1 := Nat.mul_div_cancel' hq.2.1
        have hq1_fl : (q.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq.1.2
        calc (q.2 : ℝ) * ((q.1 / q.2 : ℕ) : ℝ) = (q.1 : ℝ) := by exact_mod_cast hmul
          _ ≤ (N : ℝ) := hq1_fl
          _ ≤ X := Nat.floor_le (by linarith)
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le⟩,
        Finset.mem_Icc.mpr ⟨hdiv1, hdiv_le⟩⟩
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_Icc] at hp
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left p.2 hp.1.1))
    · intro q hq
      rw [Finset.mem_sigma, Nat.mem_divisors] at hq
      exact Sigma.ext (Nat.mul_div_cancel' hq.2.1) HEq.rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, (μ d : ℝ) * w m = if m = 1 then w 1 else 0 := by
    intro m hm
    rw [← Finset.sum_mul, sum_divisors_moebius_real (Finset.mem_Icc.mp hm).1]
    split_ifs with hm1
    · subst hm1
      ring
    · ring
  rw [Finset.sum_congr rfl hinner]
  simp [Finset.mem_Icc, hN1]

private lemma harmonic_sub_log_sub_gamma_bounds_basic {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * (k : ℝ) + 2) ≤
        (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (2 * (k : ℝ)) := by
  set b : ℕ → ℝ := fun n ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
    1 / (2 * ((n + 1 : ℕ) : ℝ))
  set d : ℕ → ℝ := fun n ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) -
    1 / (2 * ((n + 1 : ℕ) : ℝ) + 2)
  have hlog_step : ∀ m : ℕ, 1 ≤ m →
      2 / (2 * (m : ℝ) + 1) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
        Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤
          (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
    intro m hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    set t : ℝ := 1 / (2 * (m : ℝ) + 1)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hlog_eq : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
        ∫ u in (0 : ℝ)..t, 2 / (1 - u ^ 2) := by
      have hcont : ContinuousOn (fun u : ℝ ↦ 2 / (1 - u ^ 2)) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht0]
        refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu ↦ ?_
        have hu1 : u < 1 := hu.2.trans_lt ht1
        nlinarith [hu.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ Real.log ((1 + u) / (1 - u))) ?_ hcont.intervalIntegrable]
      · simp only [add_zero, sub_zero, div_one, Real.log_one]
        rw [← Real.log_div (by positivity) hm_pos.ne']
        congr 1
        simp only [t, Nat.cast_add, Nat.cast_one]
        have hden : 1 - 1 / (2 * (m : ℝ) + 1) ≠ 0 := by
          have hlt : 1 / (2 * (m : ℝ) + 1) < 1 := ht1
          linarith
        field_simp [hm_pos.ne', hden]
        ring
      · intro u hu
        rw [Set.uIcc_of_le ht0, Set.mem_Icc] at hu
        have hu1 : u < 1 := hu.2.trans_lt ht1
        have h1p : 0 < 1 + u := by linarith [hu.1]
        have h1m : 0 < 1 - u := by linarith
        have hd1 : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + u)) u :=
          (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id' u)).log h1p.ne').congr_deriv
            (by simp only [Pi.add_apply, one_div]; ring)
        have hd2 : HasDerivAt (fun x ↦ Real.log (1 - x)) ((-1) / (1 - u)) u :=
          (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).log h1m.ne').congr_deriv
            (by simp only [Pi.sub_apply]; ring)
        have hfun : (fun x ↦ Real.log (1 + x) - Real.log (1 - x)) =ᶠ[𝓝 u]
            (fun x ↦ Real.log ((1 + x) / (1 - x))) := by
          filter_upwards [lt_mem_nhds (by linarith : (-1 : ℝ) < u),
            gt_mem_nhds hu1] with x hx1 hx2
          rw [Real.log_div (by linarith) (by linarith)]
        have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
        exact ((hd1.sub hd2).congr_of_eventuallyEq hfun.symm).congr_deriv
          (by field_simp [h1p.ne', h1m.ne', hden]; ring)
    have hcont : ContinuousOn (fun u : ℝ ↦ 2 / (1 - u ^ 2)) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht0]
      refine continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun u hu ↦ ?_
      have hu1 : u < 1 := hu.2.trans_lt ht1
      nlinarith [hu.1]
    rw [hlog_eq]
    constructor
    · have hc2 : (∫ _ in (0 : ℝ)..t, (2 : ℝ)) = 2 / (2 * (m : ℝ) + 1) := by
        simp [t]
        ring
      rw [← hc2]
      refine intervalIntegral.integral_mono_on ht0 intervalIntegrable_const
        hcont.intervalIntegrable fun u hu ↦ ?_
      have hu1 : u < 1 := hu.2.trans_lt ht1
      rw [le_div_iff₀ (by nlinarith [hu.1])]
      nlinarith [sq_nonneg u]
    · have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
      have hct : (∫ _ in (0 : ℝ)..t, 2 / (1 - t ^ 2)) =
          (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have ht_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        have h1t2_eq : 1 - t ^ 2 = 4 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
          dsimp only [t]
          field_simp [ht_ne]
          ring
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [h1t2_eq]
        dsimp only [t]
        field_simp [hm_pos.ne', hm1_ne, ht_ne]
        ring
      rw [← hct]
      refine intervalIntegral.integral_mono_on ht0 hcont.intervalIntegrable
        intervalIntegrable_const fun u hu ↦ ?_
      have hu1 : u < 1 := hu.2.trans_lt ht1
      rw [div_le_div_iff₀ (by nlinarith [hu.1]) h1t2_pos]
      nlinarith [hu.1, hu.2]
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    set m : ℕ := n + 1
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hub := (hlog_step m hm1).2
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    have hrat :
        1 / ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ)) + 1 / (2 * (m : ℝ)) =
          (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_pos.ne', hm1_ne]
      ring
    change (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ)) ≤
      (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ))
    linarith
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    set m : ℕ := n + 1
    have hm1 : 1 ≤ m := by omega
    have hlb := (hlog_step m hm1).1
    have hharm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    have hrat_le :
        1 / ((m + 1 : ℕ) : ℝ) - 1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) + 1 / (2 * (m : ℝ) + 2) ≤
          2 / (2 * (m : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hd1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : 2 * ((m : ℝ) + 1) + 2 ≠ 0 := by positivity
      have hd3 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
      have hlhs :
          1 / ((m : ℝ) + 1) - 1 / (2 * ((m : ℝ) + 1) + 2) + 1 / (2 * (m : ℝ) + 2) =
            (4 * (m : ℝ) + 10) / ((2 * (m : ℝ) + 2) * (2 * ((m : ℝ) + 1) + 2)) := by
        field_simp [hd1, hd2, hd3]
        ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    change (harmonic (m + 1) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) -
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 2) ≤
      (harmonic m : ℝ) - Real.log (m : ℝ) - 1 / (2 * (m : ℝ) + 2)
    linarith
  have htend_base :
      Tendsto (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
  have htend_b : Tendsto b atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num))
    simpa [b] using htend_base.sub h0
  have htend_d : Tendsto d atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * ((n + 1 : ℕ) : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num)).atTop_add tendsto_const_nhds)
    simpa [d] using htend_base.sub h0
  have hb_le : b (k - 1) ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto htend_b (eventually_ge_atTop (k - 1) |>.mono fun n hn ↦ hb_mono hn)
  have hd_ge : Real.eulerMascheroniConstant ≤ d (k - 1) :=
    le_of_tendsto htend_d (eventually_ge_atTop (k - 1) |>.mono fun n hn ↦ hd_anti hn)
  have hk_sub : k - 1 + 1 = k := by omega
  simp only [b, d, hk_sub] at hb_le hd_ge
  constructor <;> linarith

private lemma abs_harmonic_floor_error_le_half {y : ℝ} (hy : 1 ≤ y) :
    |y * ((harmonic ⌊y⌋₊ : ℝ) - Real.log y) - Real.eulerMascheroniConstant * (⌊y⌋₊ : ℝ)| ≤
      1 / 2 := by
  set k := ⌊y⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hy)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_floor_add_one y
  have hH_le_one : (harmonic k : ℝ) - Real.log (k : ℝ) ≤ 1 := by
    rcases eq_or_lt_of_le hk1 with hkeq | hk2
    · rw [← hkeq]
      norm_num [harmonic]
    · have hb := (harmonic_sub_log_sub_gamma_bounds_basic hk1).2
      have hg : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h2k : 1 / (2 * (k : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
  set g : ℝ → ℝ := fun t ↦
    t * ((harmonic k : ℝ) - Real.log t) - Real.eulerMascheroniConstant * (k : ℝ)
  have hg_anti : AntitoneOn g (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · refine ((continuousOn_id.mul (continuousOn_const.sub ?_)).sub continuousOn_const)
      exact Real.continuousOn_log.mono fun t ht ↦ by
        rw [Set.mem_Icc] at ht
        exact (by linarith [ht.1] : t ≠ 0)
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      exact (((differentiableAt_id.mul
        (differentiableAt_const _ |>.sub (Real.differentiableAt_log ht_pos.ne'))).sub
        (differentiableAt_const _))).differentiableWithinAt
    · intro t ht
      rw [interior_Icc, Set.mem_Ioo] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hd : HasDerivAt g ((harmonic k : ℝ) - Real.log t - 1) t := by
        have hd1 := (hasDerivAt_id' t).mul
          ((hasDerivAt_const t (harmonic k : ℝ)).sub (Real.hasDerivAt_log ht_pos.ne'))
        exact ((hd1.sub (hasDerivAt_const t
          (Real.eulerMascheroniConstant * (k : ℝ)))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by dsimp only [Pi.sub_apply, Pi.mul_apply]; field_simp [ht_pos.ne']; ring)
      rw [hd.deriv]
      have hlog_ge : Real.log (k : ℝ) ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
      linarith
  have hy_mem : y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨hk_le, hy_lt.le⟩
  have hk_mem : (k : ℝ) ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have hk1_mem : (k : ℝ) + 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith, le_rfl⟩
  have hupper : g y ≤ 1 / 2 := by
    have hle := hg_anti hk_mem hy_mem hk_le
    have hb := (harmonic_sub_log_sub_gamma_bounds_basic hk1).2
    have hmul : (k : ℝ) * ((harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant) ≤
        1 / 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      calc (k : ℝ) * ((harmonic k : ℝ) - Real.log (k : ℝ) - Real.eulerMascheroniConstant)
          ≤ (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_left hb hk_pos.le
        _ = 1 / 2 := by field_simp [hk_pos.ne']
    dsimp only [g] at hle ⊢
    linarith
  have hlower : -(1 / 2 : ℝ) ≤ g y := by
    have hge := hg_anti hy_mem hk1_mem hy_lt.le
    have hb1 := (harmonic_sub_log_sub_gamma_bounds_basic (k := k + 1) (by omega)).1
    have hharm1 : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [harmonic_succ]
      push_cast
      ring
    have hk1R : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hgk1 :
        g ((k : ℝ) + 1) =
          ((k : ℝ) + 1) *
              ((harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
                Real.eulerMascheroniConstant) +
            Real.eulerMascheroniConstant - 1 := by
      dsimp only [g]
      rw [hharm1, hk1R]
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1_ne]
      ring
    have hmul1 :
        1 / 3 ≤ ((k : ℝ) + 1) *
          ((harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
            Real.eulerMascheroniConstant) := by
      calc (1 / 3 : ℝ)
          ≤ ((k : ℝ) + 1) * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 2)) := by
            rw [hk1R, mul_one_div, le_div_iff₀ (by positivity)]
            linarith
        _ ≤ ((k : ℝ) + 1) *
              ((harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) -
                Real.eulerMascheroniConstant) :=
            mul_le_mul_of_nonneg_left hb1 (by positivity)
    have hg_half := Real.one_half_lt_eulerMascheroniConstant
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma checkMoebiusSum_one_one_nonneg (X : ℝ) :
    0 ≤ checkMoebiusSum 1 1 X 1 := by
  rcases lt_or_ge X 1 with hX1 | hX1
  · rw [checkMoebiusSum_eq_zero_of_lt_one 1 1 hX1 1]
  · rcases lt_or_ge X 2 with hX2 | hX2
    · rw [checkMoebiusSum_one_of_one_le_lt_two 1 1 hX1 hX2 1, pow_one]
      exact Real.log_nonneg hX1
    · have hfloor_id := sum_moebius_sum_floor_div hX1 (fun _ ↦ (1 : ℝ))
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        at hfloor_id
      have hharm_id := sum_moebius_sum_floor_div hX1 (fun m ↦ (1 : ℝ) / (m : ℝ))
      have hharm_simp : ∀ n ∈ Finset.Icc 1 ⌊X⌋₊,
          (μ n : ℝ) * (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊, (1 : ℝ) / ((n * j : ℕ) : ℝ)) =
            (μ n : ℝ) / (n : ℝ) * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) := by
        intro n _
        have hsum_j :
            (∑ j ∈ Finset.Icc 1 ⌊X / (n : ℝ)⌋₊, (1 : ℝ) / ((n * j : ℕ) : ℝ)) =
              (1 / (n : ℝ)) * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) := by
          rw [harmonic, Rat.cast_sum, Finset.mul_sum]
          refine Finset.sum_bij' (fun j _ ↦ j - 1) (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact Finset.mem_range.mpr (by omega)
          · intro i hi
            rw [Finset.mem_range] at hi
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j hj
            rw [Finset.mem_Icc] at hj
            omega
          · intro i _
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            have hsub : j - 1 + 1 = j := by omega
            rw [hsub]
            push_cast
            ring
        rw [hsum_j]
        ring
      rw [Finset.sum_congr rfl hharm_simp] at hharm_id
      simp only [Nat.cast_one, div_one] at hharm_id
      have hcm_eq : checkMoebiusSum 1 1 X 1 =
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (X / (n : ℝ)) := by
        rw [checkMoebiusSum_apply]
        have hfilt : (Finset.Icc 1 ⌊X⌋₊).filter (Nat.Coprime · 1) = Finset.Icc 1 ⌊X⌋₊ := by
          ext n
          simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Real.rpow_one, pow_one]
      have hdiff :
          1 - Real.eulerMascheroniConstant / X - checkMoebiusSum 1 1 X 1 =
            (1 / X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (μ n : ℝ) * ((X / (n : ℝ)) * ((harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) -
                Real.log (X / (n : ℝ))) -
                  Real.eulerMascheroniConstant * (⌊X / (n : ℝ)⌋₊ : ℝ)) := by
        have hX_ne : X ≠ 0 := by linarith
        have hlhs_rew :
            1 - Real.eulerMascheroniConstant / X - checkMoebiusSum 1 1 X 1 =
              (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) * (harmonic ⌊X / (n : ℝ)⌋₊ : ℝ)) -
                (Real.eulerMascheroniConstant / X) *
                  (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) * (⌊X / (n : ℝ)⌋₊ : ℝ)) -
                ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (μ n : ℝ) / (n : ℝ) * Real.log (X / (n : ℝ)) := by
          rw [hharm_id, hfloor_id, hcm_eq, mul_one]
        rw [hlhs_rew, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_ne : (n : ℝ) ≠ 0 := by
          exact_mod_cast (by linarith [(Finset.mem_Icc.mp hn).1] : n ≠ 0)
        field_simp [hX_ne, hn_ne]
        ring
      have hsum_le :
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
              (μ n : ℝ) * ((X / (n : ℝ)) * ((harmonic ⌊X / (n : ℝ)⌋₊ : ℝ) -
                Real.log (X / (n : ℝ))) -
                  Real.eulerMascheroniConstant * (⌊X / (n : ℝ)⌋₊ : ℝ)) ≤
            (⌊X⌋₊ : ℝ) * (1 / 2) := by
        calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, _
            ≤ ∑ _ ∈ Finset.Icc 1 ⌊X⌋₊, (1 / 2 : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              rw [Finset.mem_Icc] at hn
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
              have hn_fl : (n : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast hn.2
              have hnX : (n : ℝ) ≤ X := hn_fl.trans (Nat.floor_le (by linarith))
              have hy1 : 1 ≤ X / (n : ℝ) := (one_le_div hn_pos).mpr hnX
              have hmu_abs : |(μ n : ℝ)| ≤ 1 := by
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one
              have herr := abs_harmonic_floor_error_le_half hy1
              calc (μ n : ℝ) * _ ≤ |(μ n : ℝ) * _| := le_abs_self _
                _ = |(μ n : ℝ)| * |_| := abs_mul _ _
                _ ≤ 1 * (1 / 2) := mul_le_mul hmu_abs herr (abs_nonneg _) zero_le_one
                _ = 1 / 2 := one_mul _
          _ = (⌊X⌋₊ : ℝ) * (1 / 2) := by simp [Nat.card_Icc]
      have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      have herr_tot :
          1 - Real.eulerMascheroniConstant / X - checkMoebiusSum 1 1 X 1 ≤ 1 / 2 := by
        rw [hdiff]
        have hX_pos : 0 < X := by linarith
        calc (1 / X) * ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, _
            ≤ (1 / X) * ((⌊X⌋₊ : ℝ) * (1 / 2)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ (1 / X) * (X * (1 / 2)) := by gcongr
          _ = 1 / 2 := by field_simp [hX_pos.ne']
      have hg_div : Real.eulerMascheroniConstant / X < 1 / 3 := by
        have hg := Real.eulerMascheroniConstant_lt_two_thirds
        rw [div_lt_iff₀ (by linarith)]
        linarith
      linarith

/-- Non-negativity of the coprime Möbius logarithmic sum: for all $q \ge 1$, $k \ge 1$,
$X \in \mathbb{R}$, and $\sigma \ge 1$, $0 \le \check{m}_q^{(k)}(X, \sigma)$. -/
theorem checkMoebiusSum_nonneg {q k : ℕ} (X : ℝ) {σ : ℝ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (hσ : 1 ≤ σ) :
    0 ≤ checkMoebiusSum q k X σ := by
  have h1_sigma : ∀ Y : ℝ, 0 ≤ checkMoebiusSum 1 1 Y σ := by
    intro Y
    rcases lt_or_ge Y 1 with hY1 | hY1
    · rw [checkMoebiusSum_eq_zero_of_lt_one 1 1 hY1 σ]
    · set U := Real.log Y
      have hU : 0 ≤ U := Real.log_nonneg hY1
      have hexpU : Real.exp U = Y := Real.exp_log (by linarith)
      have hσ_eq : σ = 1 + (σ - 1) := by ring
      rw [← hexpU, hσ_eq, checkMoebiusSum_one_add_eq 1 hU (σ - 1)]
      refine add_nonneg (mul_nonneg (Real.exp_nonneg _) (checkMoebiusSum_one_one_nonneg _)) ?_
      refine intervalIntegral.integral_nonneg hU fun v hv ↦ ?_
      refine mul_nonneg ?_ (checkMoebiusSum_one_one_nonneg _)
      have hε : 0 ≤ σ - 1 := by linarith
      have hUv : 0 ≤ U - v := by linarith [hv.2]
      positivity
  have h1_k : ∀ m : ℕ, 1 ≤ m → ∀ Y : ℝ, 0 ≤ checkMoebiusSum 1 m Y σ := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact h1_sigma
      · intro Y
        rcases lt_or_ge Y 1 with hY1 | hY1
        · rw [checkMoebiusSum_eq_zero_of_lt_one 1 (m + 1) hY1 σ]
        · set U := Real.log Y
          have hU : 0 ≤ U := Real.log_nonneg hY1
          have hexpU : Real.exp U = Y := Real.exp_log (by linarith)
          have hm1 : 1 ≤ m := by omega
          rw [← hexpU, checkMoebiusSum_succ_eq_integral 1 hm1 hU σ]
          refine mul_nonneg (by positivity) ?_
          exact intervalIntegral.integral_nonneg hU fun v _ ↦ ih hm1 (Real.exp v)
  exact checkMoebiusSum_nonneg_of_one (h1_k k hk) hq X

/-- Explicit finite evaluation at $q = 3$, $k = 1$, $X = 5 / 2$, and $\sigma = 1$:
$\check{m}_3^{(1)}(5 / 2, 1) = \log(5 / 2) - \frac{1}{2} \log(5 / 4)$. -/
theorem checkMoebiusSum_three_one_five_halves :
    checkMoebiusSum 3 1 (5 / 2 : ℝ) 1 =
      Real.log (5 / 2 : ℝ) - (1 / 2 : ℝ) * Real.log (5 / 4 : ℝ) := by
  have hfl : ⌊(5 / 2 : ℝ)⌋₊ = 2 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hfilt : (Finset.Icc 1 2).filter (Nat.Coprime · 3) = {1, 2} := by decide
  rw [checkMoebiusSum_apply, hfl, hfilt, Finset.sum_pair (by decide)]
  have hmu1 : μ 1 = 1 := ArithmeticFunction.moebius_apply_one
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  simp only [hmu1, hmu2, Real.rpow_one, pow_one, Nat.cast_one, div_one, Int.cast_one,
    Int.cast_neg]
  norm_num
  ring

end ArithmeticFunction
